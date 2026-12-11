import ConformalDimension.Inputs.MetricTails
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.IdentDistrib

/-!
# The logarithmic-square lower tail gives every inverse moment

Blueprint SV-13.15, paper Lemma 13.2, text lines 2838–2845. The tail to
moment conversion is the fully proved scalar DFGPS theorem reused by
ConformalDimension. No continuous-metric result is imported as a premise.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric.S13

/-- The source lower tail is eventually smaller than every prescribed power. -/
theorem eventually_log_square_exp_le_rpow {c k : ℝ} (hc : 0 < c) (hk : 0 < k) :
    ∀ᶠ T : ℝ in atTop,
      Real.exp (-c * (Real.log T) ^ 2 / Real.log (Real.log T)) ≤ T ^ (-k) := by
  have hsmall := Real.tendsto_log_atTop.eventually
    (Real.isLittleO_log_id_atTop.bound (div_pos hc hk))
  filter_upwards [hsmall, Real.tendsto_log_atTop.eventually (eventually_gt_atTop 1),
    eventually_gt_atTop 0] with T hT hl hT0
  have hlog : 0 < Real.log T := zero_lt_one.trans hl
  have hll : 0 < Real.log (Real.log T) := Real.log_pos hl
  rw [Real.rpow_def_of_pos hT0]
  apply Real.exp_le_exp.mpr
  have hbound : k * Real.log (Real.log T) ≤ c * Real.log T := by
    simp only [Real.norm_eq_abs, abs_of_pos hll, abs_of_pos hlog, id_eq] at hT
    have h := (le_div_iff₀ hk).mp (by simpa [div_mul_eq_mul_div] using hT)
    nlinarith
  apply (div_le_iff₀ hll).mpr
  nlinarith [mul_le_mul_of_nonneg_right hbound hlog.le]

/-- SV-13.15's scalar tail-integration argument, with extended inversion
retained even at zero and infinity. -/
theorem inverse_moments_of_log_square_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ≥0∞)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (htail : ∀ T : ℝ, Real.exp (Real.exp 1) ≤ T →
      P {ω | X ω < ENNReal.ofReal T⁻¹} ≤
        ENNReal.ofReal (C * Real.exp (-c * (Real.log T) ^ 2 / Real.log (Real.log T)))) :
    ∀ p : ℝ, 0 < p → ∃ M : ℝ≥0∞, M < ⊤ ∧ ∫⁻ ω, (X ω)⁻¹ ^ p ∂P ≤ M := by
  intro p hp
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_log_square_exp_le_rpow hc
    (by linarith : 0 < p + 1))
  let T₀ := max N (Real.exp (Real.exp 1))
  have hT₀ : 0 < T₀ := (Real.exp_pos _).trans_le (le_max_right _ _)
  have hT₀one : 1 ≤ T₀ :=
    (Real.one_le_exp (Real.exp_pos 1).le).trans (le_max_right _ _)
  refine ⟨ENNReal.ofReal (LQGMetric.DFGPS.momBd p (p + 1) C T₀), ENNReal.ofReal_lt_top, ?_⟩
  apply LQGMetric.DFGPS.lintegral_rpow_le_of_tail P (fun ω => (X ω)⁻¹) hp
    (by linarith) hC.le hT₀one
  intro T hT
  have hTpos : 0 < T := hT₀.trans_le hT
  have hincl : {ω | ENNReal.ofReal T < (X ω)⁻¹} ⊆
      {ω | X ω < ENNReal.ofReal T⁻¹} := by
    intro ω hω
    change ENNReal.ofReal T < (X ω)⁻¹ at hω
    change X ω < ENNReal.ofReal T⁻¹
    have h := ConformalDimension.lt_ofReal_inv_mul_of_lt_div hTpos one_pos
      (by simpa only [ENNReal.ofReal_one, one_div] using hω)
    simpa only [mul_one] using h
  exact (measure_mono hincl).trans ((htail T ((le_max_right _ _).trans hT)).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (hN T ((le_max_left _ _).trans hT)) hC.le)))

/-- Equality in law transfers every reciprocal moment without an
independence assumption on the normalization. -/
theorem inverse_moment_eq_of_identDistrib {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω')
    {X : Ω → ℝ≥0∞} {Y : Ω' → ℝ≥0∞} (h : IdentDistrib X Y P P') (p : ℝ) :
    (∫⁻ ω, (X ω)⁻¹ ^ p ∂P) = ∫⁻ ω, (Y ω)⁻¹ ^ p ∂P' :=
  (h.comp (measurable_inv.pow_const p)).lintegral_eq

end PositiveQMetric.S13

#print axioms PositiveQMetric.S13.eventually_log_square_exp_le_rpow
#print axioms PositiveQMetric.S13.inverse_moments_of_log_square_tail
#print axioms PositiveQMetric.S13.inverse_moment_eq_of_identDistrib
