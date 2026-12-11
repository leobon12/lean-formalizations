import PositiveQMetric.S03.Exponent
import PositiveQMetric.Field.Exponent

/-!
# Equation (3.2) with the shared field median and exponent

SV-03.2, paper (3.2), text lines 671–680 (PDF p. 13), with definitions
(2.8)–(2.9), text lines 355–369. The elementary growth premise is discharged
by the proved Gaussian bounds in the shared field vocabulary. The only
remaining input is the exact buffered comparison from SV-02.12 / Lemma 2.7.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter

namespace PositiveQMetric

/-- The elementary growth input is proved for the actual shared pinned median. -/
theorem elementaryPointGrowth_sharedMedian (d : Dimension) (ξ : ℝ) (ρ : Mollifier d.1) :
    ElementaryPointGrowthInput (internalPointMedian d ξ ρ) := by
  obtain ⟨A, hA, hb⟩ := exists_normalizerLogRatio_bounds d ρ
  refine ⟨|ξ| * A, mul_nonneg (abs_nonneg _) hA.le, ?_⟩
  exact hb ξ

/-- The raw limsup equality in (3.2), with the shared normalizer and exact
right-hand small-scale filter. -/
theorem upper_point_exponent_eq_shared (d : Dimension) (ξ : ℝ) (ρ : Mollifier d.1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → C(Space d.1, ℝ)) (q : ℝ)
    (hcomp : BufferedPointComparisonInput (pointQuantile P X ξ q) (internalPointMedian d ξ ρ)) :
    upperPointExponent P X ξ q = Filter.limsup (normalizerLogRatio d ξ ρ) smallScale := by
  have h := upper_point_exponent_eq P X ξ q (internalPointMedian d ξ ρ) hcomp
    (elementaryPointGrowth_sharedMedian d ξ ρ)
  change upperPointExponent P X ξ q = Filter.limsup
    (fun ε : Scale => Real.log (internalPointMedian d ξ ρ ε) / Real.log (1 / ε.1)) smallScale
  rw [show smallScale = Assembly.smallScales from right_smallScale_eq_assembly]
  exact h

/-- The full source identification `Q_p=Q`, with the shared literal median
and upper exponent, and without an exponent-limit hypothesis. -/
theorem point_exponent_eq_shared (d : Dimension) (ξ : ℝ) (ρ : Mollifier d.1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → C(Space d.1, ℝ)) (q : ℝ)
    (hcomp : BufferedPointComparisonInput (pointQuantile P X ξ q) (internalPointMedian d ξ ρ)) :
    (1 + upperPointExponent P X ξ q) / ξ = upperDistanceExponent d ξ ρ := by
  rw [upper_point_exponent_eq_shared d ξ ρ P X q hcomp]
  unfold upperDistanceExponent
  ring

#print axioms elementaryPointGrowth_sharedMedian
#print axioms upper_point_exponent_eq_shared
#print axioms point_exponent_eq_shared

end PositiveQMetric
