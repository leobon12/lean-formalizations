import LQGMetric.Prob.Quantile
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Positive moments dominate lower quantiles

Step SV-06.18, used in Corollary 6.3, display (6.6), paper text lines
1490–1497. The literal positive moment root is used for every real `p > 0`,
including `p < 1`. The lower quantile is the existing library object
`LQGMetric.lowerQuantile`; no density or absence of atoms is needed.

The library upper-tail property at the quantile subsumes the limiting
threshold argument in the blueprint.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace PositiveQMetric

/-- SV-06.18 (Corollary 6.3, paper lines 1490–1497): on a probability
space, a positive lower `q`-quantile bounds the literal `p`-th moment root
below by `(1-q)^(1/p)` times that quantile. Finite moment means ordinary
integrability of `Y^p`; there is no assumption that `p ≥ 1`. -/
theorem s06_momentRoot_ge_lowerQuantile
    {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    (hYnonneg : ∀ᵐ ω ∂P, 0 ≤ Y ω)
    {p q v : ℝ} (hp : 0 < p) (hq0 : 0 < q) (hq1 : q < 1)
    (hv : 0 < v)
    (hvq : v = LQGMetric.lowerQuantile (P.map Y) (ENNReal.ofReal q))
    (hYp : Integrable (fun ω => (Y ω) ^ p) P) :
    (1 - q) ^ (1 / p) * v ≤ (∫ ω, (Y ω) ^ p ∂P) ^ (1 / p) := by
  have htail : 1 - q ≤ P.real {ω | v ≤ Y ω} := by
    have hquantile := LQGMetric.le_measure_Ici_lowerQuantile
      (μ := P.map Y) (ENNReal.ofReal_pos.mpr hq0) (ENNReal.ofReal_lt_one.mpr hq1)
    rw [← hvq, Measure.map_apply_of_aemeasurable hY measurableSet_Ici] at hquantile
    have hreal := ENNReal.toReal_mono
      (measure_ne_top P (Y ⁻¹' Ici v)) hquantile
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hq0.le,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hq1.le)] at hreal
    exact hreal
  have hp_nonneg : ∀ᵐ ω ∂P, 0 ≤ (Y ω) ^ p :=
    hYnonneg.mono fun ω hω => Real.rpow_nonneg hω p
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hp_nonneg hYp (v ^ p)
  have htail_power : 1 - q ≤ P.real {ω | v ^ p ≤ (Y ω) ^ p} :=
    htail.trans (measureReal_mono fun ω hω => Real.rpow_le_rpow hv.le hω hp.le)
  have hmoment : (1 - q) * v ^ p ≤ ∫ ω, (Y ω) ^ p ∂P := by
    calc
      (1 - q) * v ^ p = v ^ p * (1 - q) := mul_comm _ _
      _ ≤ v ^ p * P.real {ω | v ^ p ≤ (Y ω) ^ p} :=
        mul_le_mul_of_nonneg_left htail_power (Real.rpow_nonneg hv.le p)
      _ ≤ _ := hmarkov
  have hroot := Real.rpow_le_rpow
    (mul_nonneg (sub_nonneg.mpr hq1.le) (Real.rpow_nonneg hv.le p))
    hmoment (one_div_nonneg.mpr hp.le)
  rw [Real.mul_rpow (sub_nonneg.mpr hq1.le) (Real.rpow_nonneg hv.le p),
    one_div, Real.rpow_rpow_inv hv.le hp.ne'] at hroot
  simpa only [one_div] using hroot

end PositiveQMetric

#print axioms PositiveQMetric.s06_momentRoot_ge_lowerQuantile
