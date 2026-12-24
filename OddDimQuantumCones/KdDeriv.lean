import OddDimQuantumCones.KdKernel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The derivatives of the moving average `S_d`, `d = 2m + 1`

For a continuous path `ω` of polynomial growth put `F_j(t) = ∫_0^∞ q_d^{(j)}(u) ω(t - u) du` (`convD m j ω`, `j ≤ m - 1`).
Then `F_j' = F_{j+1}` for `j ≤ m - 2`. Proof: with `W` a primitive of `ω`, integration by parts (`q^{(j)}(0+) = 0` and
exponential decay) gives `F_j(t) = ∫_0^∞ q^{(j+1)}(u) W(t - u) du`; the kernel `q^{(j+1)}` is integrable against
polynomials, so one may differentiate under the integral. Hence `S_d(ω) ∈ C^{m-1}` and `S_d(ω)^{(m-1)} = F_{m-1}`
(minus the constant `F_0(0)` if `m = 1`). This is the differentiability in Theorem 7.1.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology Real

namespace OddDimQuantumCones.Kd

open GMCTilings GMCTilings.Forgetting

variable {m j : ℕ} {ω : ℝ → ℝ}

/-- `F_j(t) = ∫_0^∞ q^{(j)}(u) ω(t - u) du`, `d = 2m + 1`. -/
noncomputable def convD (m j : ℕ) (ω : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), qdD (2 * m + 1) j u * ω (t - u)

/-- The top derivative of `S_d(ω)`: `S_d(ω)` itself if `m = 1`, and `∫_0^∞ q^{(m-1)}(u) ω(t - u) du` otherwise. -/
noncomputable def sdTop (m : ℕ) (ω : ℝ → ℝ) (t : ℝ) : ℝ :=
  if m = 1 then Sd (2 * m + 1) ω t else ∫ u in Ioi (0 : ℝ), qdD (2 * m + 1) (m - 1) u * ω (t - u)

theorem integrableOn_qdD_mul_path (hj : j + 1 ≤ m) (hc : Continuous ω) (h : PolyGrowth ω) (t : ℝ) :
    IntegrableOn (fun u => qdD (2 * m + 1) j u * ω (t - u)) (Ioi 0) := by
  obtain ⟨C, N, hC⟩ := h.exists_bound_shift t
  exact integrableOn_qdD_mul hj (hc.comp (by fun_prop)).aestronglyMeasurable hC

/-- A bound of `ω(t - u)` which is uniform for `t` near `t₀`. -/
lemma exists_bound_near (h : PolyGrowth ω) (t₀ : ℝ) : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
    ∀ t ∈ Metric.ball t₀ 1, ∀ u, 0 < u → |ω (t - u)| ≤ C * (1 + u) ^ N := by
  obtain ⟨C, N, hC⟩ := h
  have hC0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  refine ⟨C * (2 + |t₀|) ^ N, N, by positivity, fun t ht u hu => (hC _).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ N) hC0
  have h1 : |t - u| ≤ |t| + u := by simpa [abs_of_pos hu] using abs_sub t u
  have h2 : |t| ≤ |t₀| + 1 := by
    have h3 : |t - t₀| < 1 := by simpa [Real.dist_eq] using ht
    linarith [abs_sub_abs_le_abs_sub t t₀]
  nlinarith [abs_nonneg t₀]

/-- The dominating function. -/
lemma integrableOn_bound (hj : j + 1 ≤ m) {C : ℝ} (hC : 0 ≤ C) (N : ℕ) :
    IntegrableOn (fun u => |qdD (2 * m + 1) j u| * (C * (1 + u) ^ N)) (Ioi 0) := by
  have h := (integrableOn_qdD_mul hj (g := fun u => C * (1 + u) ^ N) (C := C) (N := N)
    (Measurable.aestronglyMeasurable (by fun_prop)) fun u hu => by
      rw [abs_of_nonneg (by positivity)]).norm
  refine IntegrableOn.congr_fun h (fun u hu => ?_) measurableSet_Ioi
  have hu0 : (0 : ℝ) < u := hu
  simp only [norm_mul, Real.norm_eq_abs]
  rw [abs_of_nonneg hC, abs_of_nonneg (by positivity : 0 ≤ (1 + u) ^ N)]

lemma aesm_qdD_mul (m j : ℕ) (hc : Continuous ω) (t : ℝ) :
    AEStronglyMeasurable (fun u => qdD (2 * m + 1) j u * ω (t - u)) (volume.restrict (Ioi 0)) :=
  ((measurable_qdD _ _).mul (hc.comp (by fun_prop)).measurable).aestronglyMeasurable

theorem continuous_convD (hj : j + 1 ≤ m) (hc : Continuous ω) (h : PolyGrowth ω) : Continuous (convD m j ω) := by
  refine continuous_iff_continuousAt.2 fun t₀ => ?_
  obtain ⟨C, N, hC0, hC⟩ := exists_bound_near h t₀
  refine continuousAt_of_dominated (Eventually.of_forall fun t => aesm_qdD_mul m j hc t) ?_
    (integrableOn_bound hj hC0 N) (ae_of_all _ fun u => ?_)
  · filter_upwards [Metric.ball_mem_nhds t₀ one_pos] with t ht
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u hu => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC t ht u hu) (abs_nonneg _)
  · exact continuousAt_const.mul (hc.continuousAt.comp (by fun_prop))

/-! ### The primitive of the path -/

/-- `W(t) = ∫_0^t ω`. -/
noncomputable def prim (ω : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, ω s

lemma hasDerivAt_prim (hc : Continuous ω) (t : ℝ) : HasDerivAt (prim ω) (ω t) t :=
  (hc.integral_hasStrictDerivAt 0 t).hasDerivAt

lemma continuous_prim (hc : Continuous ω) : Continuous (prim ω) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_prim hc t).continuousAt

lemma polyGrowth_prim (h : PolyGrowth ω) : PolyGrowth (prim ω) := by
  obtain ⟨C, N, hC⟩ := h
  have hC0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  refine ⟨C, N + 1, fun t => ?_⟩
  have h1 : ‖∫ s in (0 : ℝ)..t, ω s‖ ≤ C * (1 + |t|) ^ N * |t - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [Real.norm_eq_abs]
    refine (hC s).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ N) hC0)
    have hst : |s| ≤ |t| := by
      rcases le_total 0 t with ht | ht
      · rw [uIoc_of_le ht] at hs
        rw [abs_of_pos hs.1, abs_of_nonneg ht]; exact hs.2
      · rw [uIoc_of_ge ht] at hs
        rw [abs_of_nonpos hs.2, abs_of_nonpos ht]; linarith [hs.1]
    linarith
  rw [Real.norm_eq_abs, sub_zero] at h1
  refine h1.trans ?_
  rw [pow_succ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- `e^{-2u} (1 + u)^N → 0`. -/
lemma tendsto_exp_mul_pow (N : ℕ) : Tendsto (fun u : ℝ => exp (-2 * u) * (1 + u) ^ N) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)
  have h2 : Tendsto (fun u : ℝ => exp 1 * ((1 + u) ^ N * exp (-(1 + u)))) atTop (𝓝 0) := by
    simpa using h1.const_mul (exp 1)
  refine squeeze_zero' ?_ ?_ h2
  · filter_upwards [eventually_ge_atTop 0] with u hu
    positivity
  · filter_upwards [eventually_ge_atTop 0] with u hu
    have e : exp 1 * ((1 + u) ^ N * exp (-(1 + u))) = exp (-u) * (1 + u) ^ N := by
      rw [mul_left_comm, ← exp_add, mul_comm]; congr 2; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.2 (by linarith)) (by positivity)

/-- **Integration by parts**: `∫ q^{(j)}(u) ω(t - u) du = ∫ q^{(j+1)}(u) W(t - u) du` for `j ≤ m - 2`. -/
theorem convD_eq_prim (hj : j + 2 ≤ m) (hc : Continuous ω) (h : PolyGrowth ω) (t : ℝ) :
    convD m j ω t = convD m (j + 1) (prim ω) t := by
  have hWc := continuous_prim hc
  have hWp := polyGrowth_prim h
  have i1 := integrableOn_qdD_mul_path (j := j) (m := m) (by omega) hc h t
  have i2 := integrableOn_qdD_mul_path (j := j + 1) (m := m) (by omega) hWc hWp t
  have hv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt (fun u => prim ω (t - u)) (-ω (t - u)) u := fun u _ =>
    HasDerivAt.comp_const_sub t u (hasDerivAt_prim hc (t - u))
  have l0 : Tendsto (fun u => qdD (2 * m + 1) j u * prim ω (t - u)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun u => prim ω (t - u)) (𝓝[>] 0) (𝓝 (prim ω (t - 0))) :=
      ((hWc.comp (by fun_prop : Continuous fun u : ℝ => t - u)).tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using (tendsto_qdD_zero hj).mul h1
  have l1 : Tendsto (fun u => qdD (2 * m + 1) j u * prim ω (t - u)) atTop (𝓝 0) := by
    obtain ⟨B, hB0, hB⟩ := abs_qdD_le_exp (2 * m + 1) j
    obtain ⟨C, N, hC⟩ := hWp.exists_bound_shift t
    have h1 : Tendsto (fun u : ℝ => B * C * (exp (-2 * u) * (1 + u) ^ N)) atTop (𝓝 0) := by
      simpa using (tendsto_exp_mul_pow N).const_mul (B * C)
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_ge_atTop 1] with u hu
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc _ ≤ B * exp (-2 * u) * (C * (1 + u) ^ N) :=
          mul_le_mul (hB u hu) (hC u (by linarith)) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have i3 : IntegrableOn (fun u => qdD (2 * m + 1) j u * -ω (t - u)) (Ioi 0) :=
    i1.neg.congr (ae_of_all _ fun u => (mul_neg _ _).symm)
  have key := integral_Ioi_mul_deriv_eq_deriv_mul (fun u hu => hasDerivAt_qdD (2 * m + 1) j hu) hv i3 i2 l0 l1
  simp only [mul_neg, integral_neg, sub_zero, zero_sub, neg_inj] at key
  exact key

/-- **`F_j' = F_{j+1}`** for `j ≤ m - 2`. -/
theorem hasDerivAt_convD (hj : j + 2 ≤ m) (hc : Continuous ω) (h : PolyGrowth ω) (t₀ : ℝ) :
    HasDerivAt (convD m j ω) (convD m (j + 1) ω t₀) t₀ := by
  have hWc := continuous_prim hc
  have hWp := polyGrowth_prim h
  rw [show convD m j ω = convD m (j + 1) (prim ω) from funext (convD_eq_prim hj hc h)]
  obtain ⟨C, N, hC0, hC⟩ := exists_bound_near h t₀
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun t u => qdD (2 * m + 1) (j + 1) u * prim ω (t - u))
    (F' := fun t u => qdD (2 * m + 1) (j + 1) u * ω (t - u))
    (bound := fun u => |qdD (2 * m + 1) (j + 1) u| * (C * (1 + u) ^ N))
    (Metric.ball_mem_nhds t₀ one_pos) (Eventually.of_forall fun t => aesm_qdD_mul m (j + 1) hWc t)
    (integrableOn_qdD_mul_path (by omega) hWc hWp t₀) (aesm_qdD_mul m (j + 1) hc t₀) ?_
    (integrableOn_bound (by omega) hC0 N) (ae_of_all _ fun u t _ => ?_)).2
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u hu t ht => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC t ht u hu) (abs_nonneg _)
  · have h1 : HasDerivAt (fun t => prim ω (t - u)) (ω (t - u)) t :=
      HasDerivAt.comp_sub_const t u (hasDerivAt_prim hc (t - u))
    exact h1.const_mul _

/-! ### `S_d(ω) ∈ C^{m-1}` -/

theorem Sd_eq_convD (hm : 1 ≤ m) (hc : Continuous ω) (h : PolyGrowth ω) :
    Sd (2 * m + 1) ω = fun t => convD m 0 ω t - convD m 0 ω 0 := by
  funext t
  rw [Sd_eq_sub (by omega) hc h t]
  simp only [convD, qdD_zero]

/-- `S_d(ω)^{(k)} = F_k` for `1 ≤ k ≤ m - 1`. -/
theorem iteratedDeriv_Sd_eq_convD (hc : Continuous ω) (h : PolyGrowth ω) :
    ∀ k, 1 ≤ k → k + 1 ≤ m → iteratedDeriv k (Sd (2 * m + 1) ω) = convD m k ω := by
  intro k
  induction k with
  | zero => intro h1; omega
  | succ k ih =>
    intro _ hkm
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [iteratedDeriv_one, Sd_eq_convD (by omega) hc h]
      funext t
      exact ((hasDerivAt_convD (j := 0) (by omega) hc h t).sub_const _).deriv
    · rw [iteratedDeriv_succ, ih hk (by omega)]
      funext t
      exact (hasDerivAt_convD (by omega) hc h t).deriv

/-- `S_d(ω) ∈ C^{m-1}` for every continuous path of polynomial growth, `d = 2m + 1`. -/
theorem contDiff_Sd_odd (hm : 1 ≤ m) (hc : Continuous ω) (h : PolyGrowth ω) :
    ContDiff ℝ ((m - 1 : ℕ) : WithTop ℕ∞) (Sd (2 * m + 1) ω) := by
  have hS := continuous_Sd (d := 2 * m + 1) (by omega) hc h
  refine contDiff_iff_iteratedDeriv.2 ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have hk' : k ≤ m - 1 := by exact_mod_cast hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [iteratedDeriv_zero]; exact hS
    · rw [iteratedDeriv_Sd_eq_convD hc h k hk0 (by omega)]
      exact continuous_convD (by omega) hc h
  · have hk' : k < m - 1 := by exact_mod_cast hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [iteratedDeriv_zero, Sd_eq_convD hm hc h]
      exact fun t => ((hasDerivAt_convD (by omega) hc h t).sub_const _).differentiableAt
    · rw [iteratedDeriv_Sd_eq_convD hc h k hk0 (by omega)]
      exact fun t => (hasDerivAt_convD (by omega) hc h t).differentiableAt

/-- The top derivative of `S_d(ω)`. -/
theorem iteratedDeriv_Sd_odd (hm : 1 ≤ m) (hc : Continuous ω) (h : PolyGrowth ω) (t : ℝ) :
    iteratedDeriv (m - 1) (Sd (2 * m + 1) ω) t = sdTop m ω t := by
  unfold sdTop
  split_ifs with h1
  · subst h1; rw [Nat.sub_self, iteratedDeriv_zero]
  · rw [iteratedDeriv_Sd_eq_convD hc h (m - 1) (by omega) (by omega), convD]

/-- The increments of the top derivative, one formula for every `m ≥ 1`. -/
theorem iteratedDeriv_Sd_odd_sub (hm : 1 ≤ m) (hc : Continuous ω) (h : PolyGrowth ω) (s t : ℝ) :
    iteratedDeriv (m - 1) (Sd (2 * m + 1) ω) t - iteratedDeriv (m - 1) (Sd (2 * m + 1) ω) s =
      ∫ u in Ioi (0 : ℝ), qdD (2 * m + 1) (m - 1) u * (ω (t - u) - ω (s - u)) := by
  have e : ∀ r, iteratedDeriv (m - 1) (Sd (2 * m + 1) ω) r =
      convD m (m - 1) ω r - if m = 1 then convD m 0 ω 0 else 0 := fun r => by
    split_ifs with h1
    · subst h1; rw [Nat.sub_self, iteratedDeriv_zero, Sd_eq_convD le_rfl hc h]
    · rw [iteratedDeriv_Sd_eq_convD hc h (m - 1) (by omega) (by omega), sub_zero]
  rw [e, e, sub_sub_sub_cancel_right]
  unfold convD
  rw [← integral_sub (integrableOn_qdD_mul_path (by omega) hc h t) (integrableOn_qdD_mul_path (by omega) hc h s)]
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ => (mul_sub _ _ _).symm

end OddDimQuantumCones.Kd
