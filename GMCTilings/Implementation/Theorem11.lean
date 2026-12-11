import GMCTilings.Environment.Theorem11Final

/-!
# Provider of the frozen theorem `theorem11`

Implementation module of the theorem anchor `GMCTilings/Frozen/Theorem11.lean` (packet GST-SEAL; it replaces GST-FROZEN's placeholder).
It declares `GMCTilings.theorem11_impl` with the frozen statement verbatim (copied from `GMCTilings/Prototype/Statement.lean`, approved
prototype `ad704d590`), proved by `GMCTilings.Environment.theorem11_proof` (`GMCTilings.Environment.Theorem11Final`, ruling G34). It
imports library modules only, never the anchor.
Sealing (orchestrator): the anchor's body becomes `by exact GMCTilings.theorem11_impl`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
variable {d : ℕ}

/-- The main theorem. -/
theorem theorem11_impl : Theorem11Statement :=
  Environment.theorem11_proof

end GMCTilings
