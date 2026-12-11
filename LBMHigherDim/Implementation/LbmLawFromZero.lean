import LBMHigherDim.TimeChange.Law

/-!
# Provider of the frozen theorem `lbmLawFrom_zero`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/LbmLawFromZero.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.lbmLawFrom_zero_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/LBM.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.lbmLawFrom_zero'` (`LBMHigherDim.TimeChange.Law`, LBM-TC (L35)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.lbmLawFrom_zero_impl` applied to the explicit binder names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk
variable {d : ℕ}

/-- Bridge to GMCTilings' LBM law from `0` (ruling L7). -/
theorem lbmLawFrom_zero_impl (ν : Measure (Euc d)) : lbmLawFrom ν 0 = GMCTilings.lbmLaw ν :=
  by exact LBMHigherDim.lbmLawFrom_zero' ν

end LBMHigherDim
