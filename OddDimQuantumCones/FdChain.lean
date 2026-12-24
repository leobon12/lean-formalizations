import OddDimQuantumCones.FdCore
import OddDimQuantumCones.VbTop

/-!
# The chain of derivatives of the kernel `K_d`

`chain m 0` is `K_d` extended by `0` to the left (`d = 2m+1`), `chain m (i+1)` is `q_d^{(i)}` extended by `0`. Each of the first
`m` functions is a primitive of the next one. Hence the bounds of `∫ |Δ_r^j K_d|²` of order `r^{2j} log (1/r)`, used in the
proof of Proposition 7.2 (ii).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology

namespace OddDimQuantumCones.Fd

open OddDimQuantumCones.Kd OddDimQuantumCones.Vb

/-- `K_d, q_d, q_d', …` extended by `0` to `(-∞, 0]`, `d = 2m+1`. -/
noncomputable def chain (m : ℕ) : ℕ → ℝ → ℝ
  | 0 => kPrim (qdD (2 * m + 1) 0)
  | i + 1 => (Ioi 0).indicator (qdD (2 * m + 1) i)

lemma isPrim_kPrim {k : ℝ → ℝ} (hk : IntegrableOn k (Ioi 0)) : IsPrim (kPrim k) ((Ioi 0).indicator k) := by
  have hi : Integrable ((Ioi 0).indicator k) := (integrable_indicator_iff measurableSet_Ioi).2 hk
  have e : ∀ x, kPrim k x = ∫ t in (0 : ℝ)..x, (Ioi 0).indicator k t := by
    intro x
    rcases le_total 0 x with hx | hx
    · rw [kPrim, intervalIntegral.integral_of_le hx]
      exact setIntegral_congr_fun measurableSet_Ioc fun u hu => by
        rw [indicator_of_mem (show u ∈ Ioi (0 : ℝ) from hu.1)]
    · rw [kPrim_of_nonpos k hx, intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx,
        setIntegral_congr_fun (g := fun _ => (0 : ℝ)) measurableSet_Ioc fun u hu => by
          rw [indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from not_lt.2 hu.2)]]
      simp
  refine ⟨hi.locallyIntegrable, fun x y => ?_⟩
  rw [e, e, intervalIntegral.integral_interval_sub_left hi.intervalIntegrable hi.intervalIntegrable]

/-- `q^{(i)}(0+) = 0` for `i ≤ m - 2`, so `q^{(i)}` is the primitive of `q^{(i+1)}` which vanishes on the left. -/
lemma indicator_qdD_eq {m i : ℕ} (hi : i + 2 ≤ m) :
    (Ioi 0).indicator (qdD (2 * m + 1) i) = kPrim (qdD (2 * m + 1) (i + 1)) := by
  funext x
  rcases le_or_gt x 0 with hx | hx
  · rw [kPrim_of_nonpos _ hx, indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from not_lt.2 hx)]
  · rw [indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx), kPrim_eq_intervalIntegral _ hx.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hx
        (fun y hy => hasDerivAt_qdD (2 * m + 1) i hy.1)
        (intervalIntegrable_of_nonneg (integrableOn_qdD (by omega)) le_rfl hx.le) (tendsto_qdD_zero hi)
        ((hasDerivAt_qdD (2 * m + 1) i hx).continuousAt.tendsto.mono_left nhdsWithin_le_nhds), sub_zero]

lemma chain_eq {m i : ℕ} (hi : i < m) : chain m i = kPrim (qdD (2 * m + 1) i) := by
  cases i with
  | zero => rfl
  | succ i => exact indicator_qdD_eq (by omega)

lemma isPrim_chain {m i : ℕ} (hi : i < m) : IsPrim (chain m i) (chain m (i + 1)) := by
  rw [chain_eq hi]; exact isPrim_kPrim (integrableOn_qdD (by omega))

lemma measurable_iter_chain {m : ℕ} (hm : 1 ≤ m) (j : ℕ) (r : ℝ) : Measurable ((fwdDiff r)^[j] (chain m 0)) := by
  induction j with
  | zero =>
    rw [Function.iterate_zero, id, chain_eq hm]
    exact (continuous_kPrim (integrableOn_qdD (by omega))).measurable
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (ih.comp (measurable_id.add_const r)).sub ih

/-- `q^{(i)}` is square integrable for `i ≤ m - 2`. -/
lemma integrable_sq_chain {m i : ℕ} (hi : i + 2 ≤ m) : Integrable fun x => chain m (i + 1) x ^ 2 := by
  obtain ⟨A, hA, h0⟩ := abs_qdD_le m i
  obtain ⟨D, hD, h1⟩ := abs_qdD_le_exp (2 * m + 1) i
  have hmin : min 0 ((m : ℝ) - 3 / 2 - i) = 0 := by
    have : (i : ℝ) + 2 ≤ m := by exact_mod_cast hi
    exact min_eq_left (by linarith)
  have hb : ∀ x, |chain m (i + 1) x| ≤ A + D := by
    intro x
    rw [chain]
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hx]
      rcases le_total x 2 with h2 | h2
      · have := h0 x hx h2
        rw [hmin, Real.rpow_zero] at this
        linarith
      · have := h1 x (by linarith)
        have h3 : Real.exp (-2 * x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        nlinarith
    · rw [indicator_of_notMem hx, abs_zero]; positivity
  have hi1 : Integrable (chain m (i + 1)) :=
    (integrable_indicator_iff measurableSet_Ioi).2 (integrableOn_qdD (by omega))
  refine (hi1.bdd_mul (c := A + D) hi1.aestronglyMeasurable (ae_of_all _ hb)).congr (ae_of_all _ fun x => ?_)
  simp only [sq]

lemma half_le_log {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 1 / 2) : 1 / 2 ≤ Real.log (1 / r) := by
  have h2 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 / r by positivity)
  rw [one_div, inv_inv] at h2
  rw [one_div r]
  linarith

/-- Upper bound, as a `lintegral`. -/
theorem lintegral_sq_chain_le {m j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) : ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
    ∫⁻ x, ENNReal.ofReal (((fwdDiff r)^[j] (chain m 0) x) ^ 2) ≤
      ENNReal.ofReal (C * (r ^ (2 * j) * Real.log (1 / r))) := by
  rcases hjm.lt_or_eq with hlt | rfl
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hint := integrable_sq_chain (m := m) (i := i) (by omega)
    set M := ∫ x, chain m (i + 1) x ^ 2
    have hM : 0 ≤ M := integral_nonneg fun x => sq_nonneg _
    refine ⟨2 * M + 1, by positivity, fun r hr hr2 => ?_⟩
    have h := lintegral_sq_iter_le (F := chain m) (m := m) (fun i hi => isPrim_chain hi) hr 0 (i + 1) 0 (by omega)
    simp only [Function.iterate_zero, id, add_zero, zero_add] at h
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => sq_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hl := half_le_log hr hr2
    have hp : 0 ≤ r ^ (2 * (i + 1)) := by positivity
    have : M ≤ (2 * M + 1) * Real.log (1 / r) := by nlinarith
    calc r ^ (2 * (i + 1)) * M ≤ r ^ (2 * (i + 1)) * ((2 * M + 1) * Real.log (1 / r)) :=
          mul_le_mul_of_nonneg_left this hp
      _ = _ := by ring
  · obtain ⟨C, hC, hle⟩ := qdD_incr_sq_le hj
    obtain ⟨A, hA, h0, h1⟩ := exists_bounds_top hj
    refine ⟨C, hC, fun r hr hr2 => ?_⟩
    have h := lintegral_sq_iter_le (F := chain j) (m := j) (fun i hi => isPrim_chain hi) hr 1 (j - 1) 0 (by omega)
    rw [Nat.sub_add_cancel hj, zero_add, Function.iterate_one, chain_eq (by omega : j - 1 < j)] at h
    unfold fwdDiff at h
    rw [← ofReal_integral_eq_lintegral_ofReal
        (integrable_kPrim_incr_sq hA (integrableOn_top hj) h0 h1 hr hr2) (ae_of_all _ fun x => sq_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    refine (mul_le_mul_of_nonneg_left (hle r hr hr2) (by positivity)).trans (le_of_eq ?_)
    have : r ^ (2 * j) = r ^ (2 * (j - 1)) * r ^ 2 := by rw [← pow_add]; congr 1; omega
    rw [this]; ring

theorem integrable_sq_iter_chain {m j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 1 / 2) :
    Integrable fun x => ((fwdDiff r)^[j] (chain m 0) x) ^ 2 := by
  obtain ⟨C, _, h⟩ := lintegral_sq_chain_le hj hjm
  refine ⟨((measurable_iter_chain (hj.trans hjm) j r).pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => sq_nonneg _)]
  exact (h r hr hr2).trans_lt ENNReal.ofReal_lt_top

/-- **Upper bound for the kernel.** -/
theorem integral_sq_chain_le {m j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) : ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
    ∫ x, ((fwdDiff r)^[j] (chain m 0) x) ^ 2 ≤ C * (r ^ (2 * j) * Real.log (1 / r)) := by
  obtain ⟨C, hC, h⟩ := lintegral_sq_chain_le hj hjm
  refine ⟨C, hC, fun r hr hr2 => ?_⟩
  have hl := half_le_log hr hr2
  have h1 := h r hr hr2
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_sq_iter_chain hj hjm hr hr2)
    (ae_of_all _ fun x => sq_nonneg _)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1

end OddDimQuantumCones.Fd
