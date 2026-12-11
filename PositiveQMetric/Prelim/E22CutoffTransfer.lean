import HigherDimLFPP.Exist.Lemma35

/-! # Quantile transfer across a controlled cutoff error

The probability calculation used in Lemma 2.7 for a bounded cutoff change
and in transferring between sharp and convolution fields. The coupling
estimate itself, Lemma 2.6 of the paper, is an explicit prerequisite.
-/

set_option autoImplicit false

open MeasureTheory Set
open HigherDimLFPP HigherDimLFPP.Conc
open scoped ENNReal

namespace PositiveQMetric

/-- A multiplicative error on a high-probability event and Gaussian log
concentration transfer a fixed lower quantile. The lower probability level
retains the strict margin required when the laws may have atoms. -/
theorem e22_log_quantile_cutoff_transfer
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D Y : Ω → ℝ} (hD : AEMeasurable D P) (hY : AEMeasurable Y P)
    (hDpos : ∀ᵐ ω ∂P, 0 < D ω) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω)
    {bad : Set Ω} {δ : ℝ≥0∞} (hbad : P bad ≤ δ)
    {M : ℝ} (_hM : 0 ≤ M)
    (hupper : ∀ ω ∉ bad, D ω ≤ Real.exp M * Y ω)
    (hlower : ∀ ω ∉ bad, Real.exp (-M) * Y ω ≤ D ω)
    {p lo hi : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p < 1)
    (hlo0 : 0 < lo) (hlo1 : lo < 1) (hhi0 : 0 < hi) (hhi1 : hi < 1)
    (hlevels_upper : p + δ ≤ hi) (hlevels_lower : lo + δ < p)
    {m σ : ℝ} (hσ : 0 < σ)
    (htail : ∀ t : ℝ, 0 ≤ t →
      P {ω | t ≤ |Real.log (Y ω) - m|} ≤
        ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * σ ^ 2)))) :
    |Real.log (LQGMetric.lowerQuantile (P.map D) p) -
      Real.log (LQGMetric.lowerQuantile (P.map Y) p)| ≤
        M + σ * (quantileConst lo.toReal + quantileConst hi.toReal +
          2 * quantileConst p.toReal) := by
  have hqD := lowerQuantile_map_pos hD hDpos hp0 hp1
  have hqlo := lowerQuantile_map_pos hY hYpos hlo0 hlo1
  have hqhi := lowerQuantile_map_pos hY hYpos hhi0 hhi1
  have hu := L35.lowerQuantile_le_mul_of_le_mul hD hY (Real.exp_pos M).le hbad
    hupper hp0 hp1 hhi0 hhi1 hlevels_upper
  have hl := L35.mul_lowerQuantile_le_of_mul_le hD hY (Real.exp_pos (-M)) hbad
    hlower hp0 hp1 hlo0 hlo1 hlevels_lower
  have hulog := Real.log_le_log hqD hu
  have hllog := Real.log_le_log (mul_pos (Real.exp_pos (-M)) hqlo) hl
  rw [Real.log_mul (Real.exp_pos M).ne' hqhi.ne', Real.log_exp] at hulog
  rw [Real.log_mul (Real.exp_pos (-M)).ne' hqlo.ne', Real.log_exp] at hllog
  have hp := abs_lowerQuantile_sub_le_of_tail hY.log hσ htail hp0 hp1
  have hlo := abs_lowerQuantile_sub_le_of_tail hY.log hσ htail hlo0 hlo1
  have hhi := abs_lowerQuantile_sub_le_of_tail hY.log hσ htail hhi0 hhi1
  rw [← log_lowerQuantile_map_eq hY hYpos hp0 hp1] at hp
  rw [← log_lowerQuantile_map_eq hY hYpos hlo0 hlo1] at hlo
  rw [← log_lowerQuantile_map_eq hY hYpos hhi0 hhi1] at hhi
  obtain ⟨hp_low, hp_high⟩ := abs_le.mp hp
  obtain ⟨hlo_low, _⟩ := abs_le.mp hlo
  obtain ⟨_, hhi_high⟩ := abs_le.mp hhi
  have hc_lo := quantileConst_nonneg lo.toReal
  have hc_hi := quantileConst_nonneg hi.toReal
  have hc_p := quantileConst_nonneg p.toReal
  rw [abs_le]
  constructor <;> nlinarith

end PositiveQMetric

#print axioms PositiveQMetric.e22_log_quantile_cutoff_transfer
