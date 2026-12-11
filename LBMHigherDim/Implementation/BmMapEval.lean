import LBMHigherDim.Brownian.Basic

/-!
# Provider of the frozen theorem `bm_map_eval`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/BmMapEval.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.bm_map_eval_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/Brownian.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.bm_map_eval_eq` (`LBMHigherDim.Brownian.Basic`, LBM-BM (L30)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.bm_map_eval_impl` applied to the explicit binder names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk
variable {d : ℕ}

/-- Transition density: `P_x(B_t ∈ A) = ∫_A p_t(x,y) dy` for `t > 0`. -/
theorem bm_map_eval_impl (x : Euc d) {t : ℝ≥0} (ht : 0 < t) :
    (bm x).map (fun ω => ω t) = volume.withDensity fun y => ENNReal.ofReal (heat t x y) :=
  by exact LBMHigherDim.bm_map_eval_eq x ht

end LBMHigherDim
