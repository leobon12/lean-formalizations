import GMCTilings.Spec.Anchors

/-!
# Provider of the frozen theorem `exists_isWalkLaw`

Implementation module of the theorem anchor `GMCTilings/Frozen/ExistsIsWalkLaw.lean` (packet GST-FROZEN). It declares
`GMCTilings.exists_isWalkLaw_impl` with the frozen statement verbatim (copied from `GMCTilings/Prototype/Statement.lean` by
`planning/tools/gen_frozen.py`), proved by `GMCTilings.exists_isWalkLaw_proof` (`GMCTilings.Spec.Anchors`, GST-SPEC (GST-W5)). It imports library modules only, never the anchor.
Sealing (orchestrator): the anchor's body becomes `by exact GMCTilings.exists_isWalkLaw_impl`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
variable {d : ℕ}

/-- A good configuration has a walk: the cylinder law exists. -/
theorem exists_isWalkLaw_impl {S : Set (Euc d)} (hS : S.Countable) {o : Euc d} (ho : o ∈ S)
    (hπ : ∀ v ∈ S, voronoiPi S v ≠ 0 ∧ voronoiPi S v ≠ ⊤) : ∃ L, IsWalkLaw S o L :=
  by apply GMCTilings.exists_isWalkLaw_proof <;> assumption

end GMCTilings
