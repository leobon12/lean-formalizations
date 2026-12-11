import ParameterizedWalk.Coupling.ReferenceProof

/-!
# Paper Lemma 2.22, under the name of packet PW-BRIDGE1

`Lemma222Input` is proved by PW-WP9B (`lemma222Input`, `Coupling/ReferenceProof.lean`), from PW-WP3C's `IsReferenceGraph.map_stoppedPath_eq`, `IsReferenceGraph.map_stoppedLocal_eq`.
This module stays apart from `Coupling/InputBridges.lean`: `Walk/Local*.lean` cannot be imported next to `Joint/` (name clashes, see `planning/reports/PW-BRIDGE1.md`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ParameterizedWalk

/-- **Paper Lemma 2.22** (locality of the walk up to the exit), `Lemma222Input`. -/
theorem lemma222Input_holds : Lemma222Input := lemma222Input

end ParameterizedWalk
