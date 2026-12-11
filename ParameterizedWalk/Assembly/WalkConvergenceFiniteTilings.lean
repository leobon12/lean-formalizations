import ParameterizedWalk.Frozen.Theorem18Statement
import ParameterizedWalk.Coupling.FinalTheorems
import ParameterizedWalk.Coupling.InputBridges

/-!
# Provider of the frozen theorem `walkConvergence_finiteTilings` (Paper Theorem 1.8)

Assembly module of the theorem anchor `ParameterizedWalk/Frozen/WalkConvergenceFiniteTilings.lean`. It declares
`ParameterizedWalk.walkConvergence_finiteTilings_impl : Theorem18Statement`, proved by PW-WP9B's assembly (Theorem 7.1 and Theorem 7.D,
`ParameterizedWalk/Coupling/FinalTheorems.lean`, report `planning/reports/PW-WP9B.md`) from PW-BRIDGE1's two inputs
(`lInftyInput_holds`, `ballExitInputs_holds`, `ParameterizedWalk/Coupling/InputBridges.lean`, report `planning/reports/PW-BRIDGE1.md`).
Sealed by the orchestrator (ruling W29); the anchor's body is `by exact ParameterizedWalk.walkConvergence_finiteTilings_impl`.
-/

namespace ParameterizedWalk

/-- Provider of `ParameterizedWalk.walkConvergence_finiteTilings` (Paper Theorem 1.8). -/
theorem walkConvergence_finiteTilings_impl : Theorem18Statement :=
  walkConvergence_finiteTilings_of_sixInputs lInftyInput_holds ballExitInputs_holds

end ParameterizedWalk
