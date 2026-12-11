import LBMHigherDim.Prototype.Spectral

/-!
# Block SPEC, part 2: elementary facts on `ψ_χ(u) = u^χ e^{−u}`, Jensen in `[0,∞]`, power integrals near `0`

Used by Lemmas 5.19, 5.20 and L3.11 (blueprint L3, Appendix B).
* `SpecEst.psiChi_le_rpow`: `ψ_χ(v) ≤ v^χ`; `SpecEst.psiChi_le_const`: `ψ_χ(v) ≤ χ^χ` (`χ > 0`, `v ≥ 0`);
* `SpecEst.psiChi_sandwich`: if `max(a,b) ≤ F ≤ a + b` in `[0,∞]` then `ψ_χ(F) ≤ 2^χ (ψ_χ(a) + ψ_χ(b))` (`χ > 0`; at
  `F = ∞` the left side is the junk `ψ_χ(0) = 0`);
* `SpecEst.lintegral_rpow_le_rpow_lintegral`: `E[X^p] ≤ E[X^q]^{p/q}` on a probability space, `0 < p ≤ q` (Jensen);
* `SpecEst.lintegral_Ioc_rpow_lt_top`: `∫_0^1 t^p dt < ∞` for `p > −1`; `SpecEst.exp_neg_le_rpow`: `e^{−u} ≤ (a/u)^a`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim.SpecEst

/-- `e^{−u} ≤ (a/u)^a` for `a, u > 0`. -/
theorem exp_neg_le_rpow {a u : ℝ} (ha : 0 < a) (hu : 0 < u) : Real.exp (-u) ≤ (a / u) ^ a := by
  have h1 : u / a ≤ Real.exp (u / a - 1) := by linarith [Real.add_one_le_exp (u / a - 1)]
  have h2 : (u / a) ^ a ≤ Real.exp u := by
    calc (u / a) ^ a ≤ (Real.exp (u / a - 1)) ^ a := Real.rpow_le_rpow (by positivity) h1 ha.le
      _ = Real.exp (u - a) := by rw [← Real.exp_mul]; congr 1; field_simp
      _ ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
  have h3 : 0 < (u / a) ^ a := by positivity
  rw [Real.exp_neg, show a / u = (u / a)⁻¹ by rw [inv_div], Real.inv_rpow (by positivity)]
  exact inv_anti₀ h3 h2

theorem measurable_psiChi (χ : ℝ) : Measurable (psiChi χ) := by
  unfold psiChi
  exact ENNReal.measurable_ofReal.comp ((measurable_id.pow_const χ).mul (Real.measurable_exp.comp measurable_neg))

/-- `ψ_χ(v) ≤ v^χ` for `v ≥ 0`, `χ > 0`. -/
theorem psiChi_le_rpow {χ : ℝ} (hχ : 0 < χ) {v : ℝ} (hv : 0 ≤ v) : psiChi χ v ≤ ENNReal.ofReal v ^ χ := by
  unfold psiChi
  rw [ENNReal.ofReal_rpow_of_nonneg hv hχ.le]
  refine ENNReal.ofReal_le_ofReal ?_
  calc v ^ χ * Real.exp (-v) ≤ v ^ χ * 1 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith)) (Real.rpow_nonneg hv χ)
    _ = v ^ χ := mul_one _

/-- `ψ_χ(v) ≤ χ^χ` for `v ≥ 0`, `χ > 0`. -/
theorem psiChi_le_const {χ : ℝ} (hχ : 0 < χ) {v : ℝ} (hv : 0 ≤ v) : psiChi χ v ≤ ENNReal.ofReal (χ ^ χ) := by
  unfold psiChi
  refine ENNReal.ofReal_le_ofReal ?_
  rcases eq_or_lt_of_le hv with h0 | hpos
  · rw [← h0, Real.zero_rpow hχ.ne', zero_mul]; positivity
  · calc v ^ χ * Real.exp (-v) ≤ v ^ χ * (χ / v) ^ χ :=
          mul_le_mul_of_nonneg_left (exp_neg_le_rpow hχ hpos) (Real.rpow_nonneg hv χ)
      _ = χ ^ χ := by
          rw [← Real.mul_rpow hv (by positivity)]
          congr 1; field_simp

/-- **The ψ sandwich**: if `max(a,b) ≤ F ≤ a + b` then `ψ_χ(F) ≤ 2^χ (ψ_χ(a) + ψ_χ(b))` (`χ > 0`). -/
theorem psiChi_sandwich {χ : ℝ} (hχ : 0 < χ) {a b F : ℝ≥0∞} (ha : a ≤ F) (hb : b ≤ F) (hF : F ≤ a + b) :
    psiChi χ F.toReal ≤ ENNReal.ofReal (2 ^ χ) * (psiChi χ a.toReal + psiChi χ b.toReal) := by
  by_cases hFt : F = ⊤
  · rw [hFt, ENNReal.toReal_top]
    unfold psiChi
    rw [Real.zero_rpow hχ.ne', zero_mul, ENNReal.ofReal_zero]
    exact bot_le
  have hat : a ≠ ⊤ := ne_top_of_le_ne_top hFt ha
  have hbt : b ≠ ⊤ := ne_top_of_le_ne_top hFt hb
  set a' := a.toReal; set b' := b.toReal; set F' := F.toReal
  have ha' : a' ≤ F' := ENNReal.toReal_mono hFt ha
  have hb' : b' ≤ F' := ENNReal.toReal_mono hFt hb
  have hF' : F' ≤ a' + b' := by
    rw [← ENNReal.toReal_add hat hbt]; exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hat, hbt⟩) hF
  have ha0 : 0 ≤ a' := ENNReal.toReal_nonneg
  have hb0 : 0 ≤ b' := ENNReal.toReal_nonneg
  set m := max a' b'
  have hm0 : 0 ≤ m := le_max_of_le_left ha0
  have hmF : m ≤ F' := max_le ha' hb'
  have hFm : F' ≤ 2 * m := hF'.trans (by linarith [le_max_left a' b', le_max_right a' b'])
  have hpsim : psiChi χ m ≤ psiChi χ a' + psiChi χ b' := by
    rcases le_total a' b' with h | h
    · rw [show m = b' from max_eq_right h]; exact le_add_self
    · rw [show m = a' from max_eq_left h]; exact le_self_add
  refine le_trans ?_ (mul_le_mul' le_rfl hpsim)
  unfold psiChi
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hF0 : 0 ≤ F' := ha0.trans ha'
  calc F' ^ χ * Real.exp (-F') ≤ (2 * m) ^ χ * Real.exp (-m) :=
        mul_le_mul (Real.rpow_le_rpow hF0 hFm hχ.le) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
          (Real.rpow_nonneg (by positivity) χ)
    _ = 2 ^ χ * (m ^ χ * Real.exp (-m)) := by rw [Real.mul_rpow (by norm_num) hm0]; ring

/-- **Jensen** in `[0,∞]`: `∫ X^p ≤ (∫ X^q)^{p/q}` on a probability space, `0 < p ≤ q`. -/
theorem lintegral_rpow_le_rpow_lintegral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ≥0∞} (hX : AEMeasurable X μ) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    ∫⁻ ω, X ω ^ p ∂μ ≤ (∫⁻ ω, X ω ^ q ∂μ) ^ (p / q) := by
  have hq : 0 < q := hp.trans_le hpq
  have h := eLpNorm'_le_eLpNorm'_of_exponent_le hp hpq μ hX.aestronglyMeasurable
  simp only [eLpNorm', enorm_eq_self] at h
  have h2 := ENNReal.rpow_le_rpow h hp.le
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at h2
  rwa [one_div, ← div_eq_inv_mul] at h2

/-- `∫_0^1 t^p dt < ∞` for `p > −1`. -/
theorem lintegral_Ioc_rpow_lt_top {p : ℝ} (hp : -1 < p) :
    ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ p) < ⊤ := by
  have hint : IntegrableOn (fun t : ℝ => t ^ p) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (intervalIntegral.intervalIntegrable_rpow' hp)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => Real.rpow_nonneg ht.1.le p)]
  exact ENNReal.ofReal_lt_top

end LBMHigherDim.SpecEst
