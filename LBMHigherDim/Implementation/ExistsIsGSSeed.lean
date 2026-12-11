import LBMHigherDim.GMC.Seed

/-!
# Provider of the frozen theorem `exists_isGSSeed`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/ExistsIsGSSeed.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.exists_isGSSeed_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/GMC.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.exists_isGSSeed'` (`LBMHigherDim.GMC.Seed`, LBM-GMC2 (L31)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.exists_isGSSeed_impl` applied to the explicit binder names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
variable {d : ℕ}

/-- A seed exists (separability of `C_c^∞` on balls). -/
theorem exists_isGSSeed_impl (d : ℕ) : ∃ φs : ℕ → TestRd d, IsGSSeed φs :=
  by exact LBMHigherDim.exists_isGSSeed' d

end LBMHigherDim
