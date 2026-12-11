import ParameterizedWalk.Frozen.Theorem110Statement
import ParameterizedWalk.Coupling.FinalTheorems
import ParameterizedWalk.Coupling.InputBridges

/-!
# Provider of the frozen theorem `walkCoupling_shapeCondition` (Paper Theorem 1.10)

Assembly module of the theorem anchor `ParameterizedWalk/Frozen/WalkCouplingShapeCondition.lean`. It declares
`ParameterizedWalk.walkCoupling_shapeCondition_impl : Theorem110Statement`, proved by PW-WP9B's assembly (Theorem 7.1 and Theorem 7.D,
`ParameterizedWalk/Coupling/FinalTheorems.lean`, report `planning/reports/PW-WP9B.md`) from PW-BRIDGE1's two inputs
(`lInftyInput_holds`, `ballExitInputs_holds`, `ParameterizedWalk/Coupling/InputBridges.lean`, report `planning/reports/PW-BRIDGE1.md`).
Sealed by the orchestrator (ruling W29); the anchor's body is `by exact ParameterizedWalk.walkCoupling_shapeCondition_impl`.
-/

namespace ParameterizedWalk

/-- Provider of `ParameterizedWalk.walkCoupling_shapeCondition` (Paper Theorem 1.10). -/
theorem walkCoupling_shapeCondition_impl : Theorem110Statement :=
  walkCoupling_shapeCondition_of_sixInputs lInftyInput_holds ballExitInputs_holds

end ParameterizedWalk
