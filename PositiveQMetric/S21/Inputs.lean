import PositiveQMetric.Metric.Basic
import Mathlib.MeasureTheory.Measure.Basic

/-!
# External inputs for SV-21

Only conclusions from other sections are named here. No conclusion of
SV-21 is an input. The metric objects are the shared extended metrics.
-/

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace PositiveQMetric

/-- SV-14.21, Corollary 13.9, paper p. 60, lines 3230–3240:
there is a finite deterministic positive upper comparison constant,
almost surely simultaneously for all pairs. In its source application,
`E` is the canonical assignment and `D` is an arbitrary strong assignment
with the same parameters. This is the comparison conclusion alone;
it does not assume an optimal constant or any witness conclusion. -/
def S21UpperComparisonInput {X Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (D E : Ω → ExtMetric X) : Prop :=
  ∃ U : ℝ, 0 < U ∧ ∀ᵐ ω ∂μ, ∀ x y,
    E ω (x, y) ≤ ENNReal.ofReal U * D ω (x, y)

end PositiveQMetric
