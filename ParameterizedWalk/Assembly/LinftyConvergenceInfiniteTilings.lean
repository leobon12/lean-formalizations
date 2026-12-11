import ParameterizedWalk.Frozen.Theorem114Statement
import ParameterizedWalk.LInfty.Convergence

/-!
# Provider of the frozen theorem `linftyConvergence_infiniteTilings` (Paper Theorem 1.14)

Assembly module of the theorem anchor `ParameterizedWalk/Frozen/LinftyConvergenceInfiniteTilings.lean`. It declares
`ParameterizedWalk.linftyConvergence_infiniteTilings_impl : Theorem114Statement`, proved by PW-WP7B (`ParameterizedWalk/LInfty/`, report `planning/reports/PW-WP7B.md`):
`linftyConvergence_infiniteTilings_proof`. Sealed by the orchestrator after the statement audit PW-SA (ruling W25); the anchor's body is
`by exact ParameterizedWalk.linftyConvergence_infiniteTilings_impl`.
-/

namespace ParameterizedWalk

/-- Provider of `ParameterizedWalk.linftyConvergence_infiniteTilings` (Paper Theorem 1.14). -/
theorem linftyConvergence_infiniteTilings_impl : Theorem114Statement := linftyConvergence_infiniteTilings_proof

end ParameterizedWalk
