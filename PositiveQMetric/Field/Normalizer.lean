import PositiveQMetric.Field.LFPP
import PositiveQMetric.Field.WholeSpace
import HigherDimLQGMetric.LfppTight.MedianBasics

/-!
# The internal point median (2.8)

This is the lower median in the open cube `B₂(0)`, under the unit-sphere-pinned field law.
It is positive and finite for each positive approximation scale. No existence of a distance
exponent, identification with a crossing exponent, or comparison of normalizers is assumed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace PositiveQMetric

/-- `a_ε = Med D_h^ε(0,e₁;B₂(0))`, with the paper's lower-quantile convention. -/
def internalPointMedian (d : Dimension) (ξ : ℝ) (ρ : Mollifier d.1) (ε : Scale) : ℝ :=
  HigherDimLQGMetric.lowerMedian (wholeSpaceLaw d) (internalPointDistance ξ ρ ε)

/-- Literal source formula, using the actual constrained point distance via its proved bridge. -/
theorem internalPointMedian_eq_sInf (d : Dimension) (ξ : ℝ) (ρ : Mollifier d.1) (ε : Scale) :
    internalPointMedian d ξ ρ ε =
      sInf {m : ℝ | (2 : ℝ≥0∞)⁻¹ ≤ wholeSpaceLaw d {h | internalPointDistance ξ ρ ε h ≤ m}} := rfl

/-- Positivity, hence the logarithm in the exponent formula has its source meaning. -/
theorem internalPointMedian_pos (d : Dimension) (ξ : ℝ) (ρ : Mollifier d.1) (ε : Scale) :
    0 < internalPointMedian d ξ ρ ε :=
  HigherDimLQGMetric.l6a_lowerMedian_pos (wholeSpaceLaw d) _
    (measurable_internalPointDistance ξ ρ ε).aemeasurable
    (Filter.Eventually.of_forall (internalPointDistance_pos d.2 ξ ρ ε))

/-- Full lower-quantile characterization; in particular the infimum has no junk value. -/
theorem internalPointMedian_le_iff (d : Dimension) (ξ : ℝ) (ρ : Mollifier d.1)
    (ε : Scale) (m : ℝ) :
    internalPointMedian d ξ ρ ε ≤ m ↔
      (2 : ℝ≥0∞)⁻¹ ≤ wholeSpaceLaw d {h | internalPointDistance ξ ρ ε h ≤ m} := by
  have hm := measurable_internalPointDistance ξ ρ ε
  let μ := (wholeSpaceLaw d).map (internalPointDistance ξ ρ ε)
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  rw [internalPointMedian, HigherDimLQGMetric.l6a_lowerMedian_eq_lowerQuantile_map _ _ hm.aemeasurable]
  rw [← LQGMetric.le_measure_Iic_iff_lowerQuantile_le
    (by norm_num : (0 : ℝ≥0∞) < 2⁻¹) (by norm_num : (2⁻¹ : ℝ≥0∞) < 1)]
  rw [Measure.map_apply hm measurableSet_Iic]
  rfl

end PositiveQMetric
