import GMCTilings.Spec.Anchors

/-!
# Provider of the frozen theorem `coneRadialLaw_isProbability`

Implementation module of the theorem anchor `GMCTilings/Frozen/ConeRadialLawIsProbability.lean` (packet GST-FROZEN). It declares
`GMCTilings.coneRadialLaw_isProbability_impl` with the frozen statement verbatim (copied from `GMCTilings/Prototype/Statement.lean` by
`planning/tools/gen_frozen.py`), proved by `GMCTilings.coneRadialLaw_isProbability_proof` (`GMCTilings.Spec.Anchors`, GST-SPEC (GST-W2)). It imports library modules only, never the anchor.
Sealing (orchestrator): the anchor's body becomes `by exact GMCTilings.coneRadialLaw_isProbability_impl`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
variable {d : ℕ}

/-- Lemma 2.K: (2.2) defines a probability law, for every `κ > 0`. -/
theorem coneRadialLaw_isProbability_impl (hd : 3 ≤ d) {κ : ℝ} (hκ : 0 < κ) :
    IsProbabilityMeasure (coneRadialLaw d κ) :=
  by apply GMCTilings.coneRadialLaw_isProbability_proof <;> assumption

end GMCTilings
