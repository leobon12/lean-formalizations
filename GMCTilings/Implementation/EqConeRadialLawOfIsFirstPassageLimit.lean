import GMCTilings.Spec.Anchors

/-!
# Provider of the frozen theorem `eq_coneRadialLaw_of_isFirstPassageLimit`

Implementation module of the theorem anchor `GMCTilings/Frozen/EqConeRadialLawOfIsFirstPassageLimit.lean` (packet GST-FROZEN). It declares
`GMCTilings.eq_coneRadialLaw_of_isFirstPassageLimit_impl` with the frozen statement verbatim (copied from `GMCTilings/Prototype/Statement.lean` by
`planning/tools/gen_frozen.py`), proved by `GMCTilings.eq_coneRadialLaw_of_isFirstPassageLimit_proof` (`GMCTilings.Spec.Anchors`, GST-SPEC (GST-W2)). It imports library modules only, never the anchor.
Sealing (orchestrator): the anchor's body becomes `by exact GMCTilings.eq_coneRadialLaw_of_isFirstPassageLimit_impl`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
variable {d : ℕ}

/-- **Faithfulness lemma of ruling G10.** A first-passage limit law, if one exists, is `coneRadialLaw`; so the theorem proved is the
paper's theorem for the paper's cone, without assuming that the limit exists. -/
theorem eq_coneRadialLaw_of_isFirstPassageLimit_impl (hd : 3 ≤ d) {κ : ℝ} (hκ : 0 < κ) {Q : Measure C(ℝ, ℝ)}
    [IsProbabilityMeasure Q] (hQ : IsFirstPassageLimit d κ Q) : Q = coneRadialLaw d κ :=
  by apply GMCTilings.eq_coneRadialLaw_of_isFirstPassageLimit_proof <;> assumption

end GMCTilings
