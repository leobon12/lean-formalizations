import GMCTilings.Field.MovingAverage
import GMCTilings.Forgetting.Memory

/-!
# The derivatives of the kernel `q_d`

On `(0, ∞)`, `q_d^{(j)} = (d-2) ∑_{i ≤ j} c_{j,i} q_{i, a-i}` with `a = (d-4)/2` and
`q_{k,a}(x) = e^{-2(k+1)x} (1 - e^{-2x})^a` (`GMCTilings.Forgetting.qk`). Here: the definition `qdD d j`, the
derivative, the bounds at `0` and at infinity, the limit `0` at `0+` of the lower derivatives, the lower bound of the
top kernel, and the integrability against polynomials.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology Real

namespace OddDimQuantumCones.Kd

open GMCTilings GMCTilings.Forgetting

/-! ### Definition and derivative -/

/-- The coefficients `c_{j,i}` of `q_{i, a-i}` in the `j`th derivative of `q_{0,a}`. -/
noncomputable def qc (a : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | j + 1, 0 => -2 * qc a j 0
  | j + 1, i + 1 => -2 * ((i : ℝ) + 2) * qc a j (i + 1) + 2 * (a - i) * qc a j i

/-- `q_d^{(j)}` on `(0, ∞)`. -/
noncomputable def qdD (d j : ℕ) (x : ℝ) : ℝ :=
  ((d : ℝ) - 2) * ∑ i ∈ Finset.range (j + 1),
    qc (((d : ℝ) - 4) / 2) j i * qk i (((d : ℝ) - 4) / 2 - i) x

lemma qc_of_lt (a : ℝ) : ∀ {j i : ℕ}, j < i → qc a j i = 0
  | 0, 0, h => absurd h (lt_irrefl _)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | j + 1, i + 1, h => by
    rw [qc, qc_of_lt a (show j < i + 1 by omega), qc_of_lt a (show j < i by omega)]; ring

lemma qdD_zero_apply (d : ℕ) (x : ℝ) : qdD d 0 x = qd d x := by
  simp [qdD, qc, qd_eq_qk]

lemma qdD_zero (d : ℕ) : qdD d 0 = qd d := funext (qdD_zero_apply d)

lemma measurable_qdD (d j : ℕ) : Measurable (qdD d j) := by
  unfold qdD
  exact (Finset.measurable_sum _ fun i _ => (measurable_qk _ _).const_mul _).const_mul _

/-- `qdD d (j+1)` is the derivative of `qdD d j` on `(0, ∞)`. -/
theorem hasDerivAt_qdD (d j : ℕ) {x : ℝ} (hx : 0 < x) : HasDerivAt (qdD d j) (qdD d (j + 1) x) x := by
  unfold qdD
  set a : ℝ := ((d : ℝ) - 4) / 2
  have h := (HasDerivAt.fun_sum (u := Finset.range (j + 1)) fun i _ =>
    (hasDerivAt_qk i (a - i) hx).const_mul (qc a j i)).const_mul ((d : ℝ) - 2)
  refine h.congr_deriv ?_
  congr 1
  rw [Finset.sum_range_succ' _ (j + 1)]
  have e1 : ∀ i : ℕ, qc a (j + 1) (i + 1) * qk (i + 1) (a - ((i + 1 : ℕ) : ℝ)) x =
      qc a j (i + 1) * (-2 * (((i + 1 : ℕ) : ℝ) + 1) * qk (i + 1) (a - ((i + 1 : ℕ) : ℝ)) x) +
        qc a j i * (2 * (a - i) * qk (i + 1) (a - i - 1) x) := fun i => by
    rw [show a - (i : ℝ) - 1 = a - ((i + 1 : ℕ) : ℝ) by push_cast; ring, qc]
    push_cast; ring
  have e0 : ∀ i : ℕ, qc a j i * (-2 * ((i : ℝ) + 1) * qk i (a - i) x +
      2 * (a - i) * qk (i + 1) (a - i - 1) x) = qc a j i * (-2 * ((i : ℝ) + 1) * qk i (a - i) x) +
        qc a j i * (2 * (a - i) * qk (i + 1) (a - i - 1) x) := fun i => mul_add _ _ _
  simp_rw [e1, e0, Finset.sum_add_distrib]
  have e2 := Finset.sum_range_succ' (fun i : ℕ => qc a j i * (-2 * ((i : ℝ) + 1) * qk i (a - i) x)) (j + 1)
  have e3 := Finset.sum_range_succ (fun i : ℕ => qc a j i * (-2 * ((i : ℝ) + 1) * qk i (a - i) x)) (j + 1)
  rw [qc_of_lt a (Nat.lt_succ_self j), zero_mul, add_zero] at e3
  rw [e3] at e2
  rw [e2, qc]
  push_cast
  ring

lemma continuousOn_qdD (d j : ℕ) : ContinuousOn (qdD d j) (Ioi 0) := fun _ hx =>
  (hasDerivAt_qdD d j hx).continuousAt.continuousWithinAt

/-! ### Bounds -/

/-- `x/4 ≤ 1 - e^{-2x}` on `(0, 2]`. -/
lemma le_one_sub_exp {x : ℝ} (hx : 0 < x) (hx2 : x ≤ 2) : x / 4 ≤ 1 - exp (-2 * x) := by
  have h1 : exp (-2 * x) ≤ (1 + 2 * x)⁻¹ := by
    rw [show -2 * x = -(2 * x) by ring, exp_neg]
    exact inv_anti₀ (by linarith) (by linarith [add_one_le_exp (2 * x)])
  have h2 : (1 + 2 * x)⁻¹ ≤ 1 - x / 4 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  linarith

lemma one_sub_exp_le (x : ℝ) : 1 - exp (-2 * x) ≤ 2 * x := by
  linarith [add_one_le_exp (-2 * x)]

lemma abs_qk_le_rpow (k : ℕ) (b : ℝ) {x : ℝ} (hx : 0 < x) : |qk k b x| ≤ (1 - exp (-2 * x)) ^ b := by
  have h1 := one_sub_exp_pos hx
  have h2 : exp (-2 * ((k : ℝ) + 1) * x) ≤ 1 := by
    rw [exp_le_one_iff]; have : (0 : ℝ) ≤ k * x := by positivity
    nlinarith
  unfold qk
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (by positivity) h2

/-- The bound of one term at `0`. -/
lemma abs_qk_le_min (k : ℕ) {b e : ℝ} (heb : e ≤ b) (he : e ≤ 0) {x : ℝ} (hx : 0 < x) (hx2 : x ≤ 2) :
    |qk k b x| ≤ (1 / 4 : ℝ) ^ e * x ^ e := by
  have h1 := one_sub_exp_pos hx
  calc |qk k b x| ≤ (1 - exp (-2 * x)) ^ b := abs_qk_le_rpow k b hx
    _ ≤ (1 - exp (-2 * x)) ^ e := Real.rpow_le_rpow_of_exponent_ge h1 (one_sub_exp_lt_one x).le heb
    _ ≤ (x / 4) ^ e := Real.rpow_le_rpow_of_nonpos (by linarith) (le_one_sub_exp hx hx2) he
    _ = _ := by rw [← Real.mul_rpow (by norm_num) hx.le]; congr 1; ring

/-- The bound of `q_d^{(j)}` at `0`, every `d`. -/
theorem abs_qdD_le_gen (d j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, 0 < x → x ≤ 2 →
    |qdD d j x| ≤ C * x ^ min 0 (((d : ℝ) - 4) / 2 - j) := by
  set a : ℝ := ((d : ℝ) - 4) / 2 with ha
  set e : ℝ := min 0 (a - j)
  refine ⟨|(d : ℝ) - 2| * ∑ i ∈ Finset.range (j + 1), |qc a j i| * (1 / 4 : ℝ) ^ e, by positivity,
    fun x hx hx2 => ?_⟩
  unfold qdD
  rw [← ha, abs_mul, mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i hi => ?_)) (abs_nonneg _)
  rw [abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left (abs_qk_le_min i ?_ (min_le_left _ _) hx hx2) (abs_nonneg _)
  have : (i : ℝ) ≤ j := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  exact (min_le_right _ _).trans (by linarith)

lemma cast_odd (m : ℕ) : (((2 * m + 1 : ℕ) : ℝ) - 4) / 2 = (m : ℝ) - 3 / 2 := by push_cast; ring

/-- **Bound at `0`**: `|q^{(j)}(x)| ≤ C x^{min(0, m - 3/2 - j)}` on `(0, 2]`. -/
theorem abs_qdD_le (m j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, 0 < x → x ≤ 2 →
    |qdD (2 * m + 1) j x| ≤ C * x ^ min 0 ((m : ℝ) - 3 / 2 - j) := by
  have := abs_qdD_le_gen (2 * m + 1) j
  rwa [cast_odd] at this

/-- **Bound at infinity**: `|q^{(j)}(x)| ≤ C e^{-2x}` on `[x₀, ∞)`, every `x₀ > 0`. -/
theorem abs_qdD_le_exp_of_le (d j : ℕ) {x₀ : ℝ} (hx₀ : 0 < x₀) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, x₀ ≤ x →
    |qdD d j x| ≤ C * exp (-2 * x) := by
  set a : ℝ := ((d : ℝ) - 4) / 2 with ha
  have hp := one_sub_exp_pos hx₀
  refine ⟨|(d : ℝ) - 2| * ∑ i ∈ Finset.range (j + 1),
    |qc a j i| * (1 + (1 - exp (-2 * x₀)) ^ (a - i)), by positivity, fun x hx => ?_⟩
  unfold qdD
  rw [← ha, abs_mul, mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => ?_)) (abs_nonneg _)
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_qk_le i (a - i) hx₀ hx) (abs_nonneg _)

/-- **Bound at infinity**: `|q^{(j)}(x)| ≤ C e^{-2x}` on `[1, ∞)`. -/
theorem abs_qdD_le_exp (d j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, 1 ≤ x → |qdD d j x| ≤ C * exp (-2 * x) :=
  abs_qdD_le_exp_of_le d j one_pos

/-- The top kernel `k = q^{(m-1)}`: `|k(x)| ≤ C x^{-1/2}` on `(0, 2]`. -/
theorem abs_qdD_top_le {m : ℕ} (hm : 1 ≤ m) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, 0 < x → x ≤ 2 →
    |qdD (2 * m + 1) (m - 1) x| ≤ C * x ^ (-(1 / 2 : ℝ)) := by
  have := abs_qdD_le m (m - 1)
  rwa [Nat.cast_sub hm, show (m : ℝ) - 3 / 2 - ((m : ℝ) - (1 : ℕ)) = -(1 / 2) by push_cast; ring,
    min_eq_right (by norm_num)] at this

/-- The derivative `k' = q^{(m)}` of the top kernel: `|k'(x)| ≤ C x^{-3/2}` on `(0, 2]`. -/
theorem abs_qdD_top_deriv_le (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, 0 < x → x ≤ 2 →
    |qdD (2 * m + 1) m x| ≤ C * x ^ (-(3 / 2 : ℝ)) := by
  have := abs_qdD_le m m
  rwa [show (m : ℝ) - 3 / 2 - m = -(3 / 2) by ring, min_eq_right (by norm_num)] at this

/-- The derivative of the top kernel, with the index `m` written out. -/
theorem hasDerivAt_qdD_top {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (qdD (2 * m + 1) (m - 1)) (qdD (2 * m + 1) m x) x := by
  have := hasDerivAt_qdD (2 * m + 1) (m - 1) hx
  rwa [Nat.sub_add_cancel hm] at this

lemma tendsto_qk_zero (k : ℕ) {b : ℝ} (hb : 0 < b) : Tendsto (qk k b) (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous (qk k b) := by
    unfold qk
    exact (by fun_prop : Continuous fun x : ℝ => exp (-2 * ((k : ℝ) + 1) * x)).mul
      ((by fun_prop : Continuous fun x : ℝ => 1 - exp (-2 * x)).rpow_const fun _ => Or.inr hb.le)
  have h0 : qk k b 0 = 0 := by simp [qk, Real.zero_rpow hb.ne']
  have h1 := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rwa [h0] at h1

/-- `q^{(j)}(0+) = 0` for `j ≤ m - 2`. -/
theorem tendsto_qdD_zero {m j : ℕ} (hj : j + 2 ≤ m) : Tendsto (qdD (2 * m + 1) j) (𝓝[>] 0) (𝓝 0) := by
  have hj' : (j : ℝ) + 2 ≤ m := by exact_mod_cast hj
  have h : Tendsto (fun x => (((2 * m + 1 : ℕ) : ℝ) - 2) * ∑ i ∈ Finset.range (j + 1),
      qc ((((2 * m + 1 : ℕ) : ℝ) - 4) / 2) j i * qk i ((((2 * m + 1 : ℕ) : ℝ) - 4) / 2 - i) x)
      (𝓝[>] 0) (𝓝 ((((2 * m + 1 : ℕ) : ℝ) - 2) * ∑ i ∈ Finset.range (j + 1),
        qc ((((2 * m + 1 : ℕ) : ℝ) - 4) / 2) j i * 0)) := by
    refine (tendsto_finsetSum _ fun i hi => (tendsto_qk_zero i ?_).const_mul _).const_mul _
    have : (i : ℝ) ≤ j := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [cast_odd]; linarith
  simp only [mul_zero, Finset.sum_const_zero] at h
  exact h

/-- The leading coefficient is positive as long as the exponents stay positive. -/
lemma qc_diag_pos {a : ℝ} : ∀ {j : ℕ}, (∀ i < j, 0 < a - (i : ℝ)) → 0 < qc a j j
  | 0, _ => by simp [qc]
  | j + 1, h => by
    have h1 := qc_diag_pos (a := a) (j := j) fun i hi => h i (by omega)
    have h2 := h j (by omega)
    rw [qc, qc_of_lt a (Nat.lt_succ_self j)]
    have : 0 < 2 * (a - j) * qc a j j := by positivity
    linarith

/-- **Lower bound**: the top kernel is `≥ c x^{-1/2}` near `0`. -/
theorem qdD_lower {m : ℕ} (hm : 1 ≤ m) : ∃ c u₀ : ℝ, 0 < c ∧ 0 < u₀ ∧ ∀ x ∈ Ioc 0 u₀,
    c * x ^ (-(1 / 2 : ℝ)) ≤ qdD (2 * m + 1) (m - 1) x := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set a : ℝ := (((2 * (n + 1) + 1 : ℕ) : ℝ) - 4) / 2 with ha
  have ha' : a = (n : ℝ) - 1 / 2 := by rw [ha]; push_cast; ring
  set L := qc a n n with hL
  have hLpos : 0 < L := qc_diag_pos fun i hi => by
    have : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    rw [ha']; linarith
  -- the lower order terms tend to `0`
  have hrest : Tendsto (fun x => ∑ i ∈ Finset.range n, qc a n i * qk i (a - i) x) (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_finsetSum (Finset.range n) fun i hi =>
      (tendsto_qk_zero i (b := a - i) (by
        have : (i : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hi
        rw [ha']; linarith)).const_mul (qc a n i)
    simpa using this
  -- the factor `e^{-2(n+1)x}` tends to `1`
  have hexp : Tendsto (fun x : ℝ => exp (-2 * ((n : ℝ) + 1) * x)) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous fun x : ℝ => exp (-2 * ((n : ℝ) + 1) * x) := by fun_prop
    have := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  have ev1 := hexp.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
  have ev2 := hrest.eventually (lt_mem_nhds (show -(L / 8) < 0 by linarith))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (ev1.and ev2)
  have hu0 : (0 : ℝ) < u := hu
  have hd2 : (0 : ℝ) < ((2 * (n + 1) + 1 : ℕ) : ℝ) - 2 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨(((2 * (n + 1) + 1 : ℕ) : ℝ) - 2) * (L / 8), min u 1, by positivity, by positivity,
    fun x hx => ?_⟩
  have hx0 : 0 < x := hx.1
  have hx1 : x ≤ 1 := hx.2.trans (min_le_right _ _)
  obtain ⟨h1, h2⟩ := hsub ⟨hx0, hx.2.trans (min_le_left _ _)⟩
  unfold qdD
  rw [← ha, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hd2.le
  rw [Finset.sum_range_succ, ← hL, show a - (n : ℝ) = -(1 / 2) by rw [ha']; ring]
  -- `(1 - e^{-2x})^{-1/2} ≥ (2x)^{-1/2} ≥ x^{-1/2} / 2`, and `x^{-1/2} ≥ 1`
  have hX : 1 ≤ x ^ (-(1 / 2 : ℝ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx0 hx1 (by norm_num)
  have h3 : 1 / 2 * x ^ (-(1 / 2 : ℝ)) ≤ (1 - exp (-2 * x)) ^ (-(1 / 2 : ℝ)) := by
    have e1 : (2 * x) ^ (-(1 / 2 : ℝ)) ≤ (1 - exp (-2 * x)) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (one_sub_exp_pos hx0) (one_sub_exp_le x) (by norm_num)
    have e2 : (1 / 2 : ℝ) ≤ 2 ^ (-(1 / 2 : ℝ)) := by
      have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) (show (-1 : ℝ) ≤ -(1 / 2) by norm_num)
      rw [Real.rpow_neg_one] at this
      linarith
    rw [Real.mul_rpow (by norm_num) hx0.le] at e1
    exact (mul_le_mul_of_nonneg_right e2 (by linarith)).trans e1
  have h4 : 1 / 4 * x ^ (-(1 / 2 : ℝ)) ≤ qk n (-(1 / 2)) x := by
    unfold qk
    have := mul_le_mul h1.le h3 (by positivity) (exp_pos _).le
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 hLpos.le
  have h6 : L / 8 ≤ L / 8 * x ^ (-(1 / 2 : ℝ)) := le_mul_of_one_le_right (by positivity) hX
  linarith

/-! ### Integrability -/

/-- `q^{(j)}` is integrable against polynomials for `j ≤ m - 1`. -/
theorem integrableOn_qdD_mul {m j : ℕ} (hj : j + 1 ≤ m) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ioi 0))) {C : ℝ} {N : ℕ}
    (hb : ∀ u, 0 < u → |g u| ≤ C * (1 + u) ^ N) :
    IntegrableOn (fun u => qdD (2 * m + 1) j u * g u) (Ioi 0) := by

  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hb 1 one_pos)) (by positivity)
  have hj' : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
  obtain ⟨A, hA0, hA⟩ := abs_qdD_le m j
  obtain ⟨B, hB0, hB⟩ := abs_qdD_le_exp (2 * m + 1) j
  have hgm : AEStronglyMeasurable (fun u => qdD (2 * m + 1) j u * g u) (volume.restrict (Ioi 0)) :=
    (measurable_qdD _ _).aestronglyMeasurable.mul hg
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ), integrableOn_union]
  constructor
  · have hr : IntegrableOn (fun u : ℝ => A * C * 2 ^ N * u ^ min 0 ((m : ℝ) - 3 / 2 - j)) (Ioc 0 1) := by
      have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (r := min 0 ((m : ℝ) - 3 / 2 - j)) (lt_min (by norm_num) (by linarith))
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 h).const_mul _
    refine Integrable.mono' hr (hgm.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun u hu => ?_)
    have h1 := hA u hu.1 (by linarith [hu.2])
    have h2 : |g u| ≤ C * 2 ^ N := (hb u hu.1).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [hu.1]) (by linarith [hu.2]) N) hC)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc _ ≤ A * u ^ min 0 ((m : ℝ) - 3 / 2 - j) * (C * 2 ^ N) :=
          mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hA0 (Real.rpow_nonneg hu.1.le _))
      _ = _ := by ring
  · -- on `(1, ∞)`: `e^{-2u} (1+u)^N` is integrable, seen from `q_4(u) = 2 e^{-2u}`
    have h4 : IntegrableOn (fun u => qd 4 u * (B * C * (1 + u) ^ N)) (Ioi 0) :=
      integrableOn_qd_mul (by norm_num) (C := B * C) (N := N) (Measurable.aestronglyMeasurable (by fun_prop))
        fun u hu => by rw [abs_of_nonneg (by positivity)]
    refine Integrable.mono' (h4.mono_set (Ioi_subset_Ioi zero_le_one))
      (hgm.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl)) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u hu => ?_)
    have hu1 : (1 : ℝ) < u := hu
    have hq : qd 4 u = 2 * exp (-2 * u) := by unfold qd; norm_num
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, hq]
    calc _ ≤ B * exp (-2 * u) * (C * (1 + u) ^ N) :=
          mul_le_mul (hB u hu1.le) (hb u (by linarith)) (abs_nonneg _) (by positivity)
      _ ≤ 2 * (B * exp (-2 * u) * (C * (1 + u) ^ N)) := by
          have : 0 ≤ B * exp (-2 * u) * (C * (1 + u) ^ N) := by positivity
          linarith
      _ = _ := by ring

theorem integrableOn_qdD {m j : ℕ} (hj : j + 1 ≤ m) : IntegrableOn (qdD (2 * m + 1) j) (Ioi 0) := by
  simpa using integrableOn_qdD_mul hj (g := fun _ => 1) aestronglyMeasurable_const (C := 1) (N := 0)
    fun u _ => by simp

end OddDimQuantumCones.Kd
