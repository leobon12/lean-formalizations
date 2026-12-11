import ParameterizedWalk.Frozen.Theorem113Statement
import ParameterizedWalk.LInfty.Regularity

/-!
# Provider of the frozen theorem `linftyConvergence_finiteTilings` (Paper Theorem 1.13)

Assembly module of the theorem anchor `ParameterizedWalk/Frozen/LinftyConvergenceFiniteTilings.lean`. It declares
`ParameterizedWalk.linftyConvergence_finiteTilings_impl : Theorem113Statement`, proved by PW-WP7B (`ParameterizedWalk/LInfty/`, report `planning/reports/PW-WP7B.md`):
`linftyConvergence_finiteTilings_proof`. Sealed by the orchestrator after the statement audit PW-SA (ruling W25); the anchor's body is
`by exact ParameterizedWalk.linftyConvergence_finiteTilings_impl`.
-/

namespace ParameterizedWalk

/-- Provider of `ParameterizedWalk.linftyConvergence_finiteTilings` (Paper Theorem 1.13). -/
theorem linftyConvergence_finiteTilings_impl : Theorem113Statement := linftyConvergence_finiteTilings_proof

end ParameterizedWalk
