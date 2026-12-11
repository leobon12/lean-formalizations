import LBMHigherDim.Field.Rotation

/-!
# Provider of the frozen theorem `isomComp_apply`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/IsomCompApply.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.isomComp_apply_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/TierA.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.isomComp_apply'` (`LBMHigherDim.Field.Rotation`, LBM-FIELD (L36)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.isomComp_apply_impl` applied to the explicit binder names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)
variable {d : ℕ}

theorem isomComp_apply_impl (U : Rd d ≃ₗᵢ[ℝ] Rd d) (h : DistRd d) (φ : TestRd d) :
    isomComp U h φ = h (testIsomPull U φ) :=
  by exact LBMHigherDim.isomComp_apply' U h φ

end LBMHigherDim
