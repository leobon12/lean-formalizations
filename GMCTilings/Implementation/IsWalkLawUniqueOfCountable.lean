import GMCTilings.Spec.Anchors

/-!
# Provider of the frozen theorem `IsWalkLaw.unique_of_countable`

Implementation module of the theorem anchor `GMCTilings/Frozen/IsWalkLawUniqueOfCountable.lean` (packet GST-FROZEN). It declares
`GMCTilings.IsWalkLaw.unique_of_countable_impl` with the frozen statement verbatim (copied from `GMCTilings/Prototype/Statement.lean` by
`planning/tools/gen_frozen.py`), proved by `GMCTilings.IsWalkLaw.unique_of_countable_proof` (`GMCTilings.Spec.Anchors`, GST-SPEC (GST-W7)). It imports library modules only, never the anchor.
Sealing (orchestrator): the anchor's body becomes `by exact GMCTilings.IsWalkLaw.unique_of_countable_impl`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
variable {d : ℕ}

/-- E1 (GST-SA SA#07; proposed there as `IsWalkLaw.unique`, a name already taken by `Limit/WalkLaw.lean`): on a countable `S` with
`0 < π < ∞`, the cylinders pin down the walk law (T1 Def 1.O). -/
theorem IsWalkLaw.unique_of_countable_impl {S : Set (Euc d)} (hS : S.Countable) {o : Euc d} (ho : o ∈ S)
    (hπ : ∀ v ∈ S, voronoiPi S v ≠ 0 ∧ voronoiPi S v ≠ ⊤) {L L' : Measure (ℕ → Euc d)}
    (hL : IsWalkLaw S o L) (hL' : IsWalkLaw S o L') : L = L' :=
  by apply GMCTilings.IsWalkLaw.unique_of_countable_proof <;> assumption

end GMCTilings
