import LBMHigherDim.Frozen.CopyTwoSidedWienerLaw
import LBMHigherDim.Frozen.CopyIsBMPath
import BouRabeeGwynne.PaperObjects
import HigherDimLFPP.Frozen.Rd
import HigherDimLQGMetric.Frozen.DistRd
import GMCTilings.Field.TwoSidedBM
import Mathlib

/-!
# Provider of the frozen theorem `Copy.isBMPath_twoSidedWienerLaw`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/CopyIsBMPathTwoSidedWienerLaw.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.Copy.isBMPath_twoSidedWienerLaw_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/Defs.lean` by `planning/tools/gen_frozen.py`), proved by the tactic proof below (`('frozen-env', ['GMCTilings.Field.TwoSidedBM'])`, LBM-ARCH r3 (SA#07); `Copy.isBMPath_iff` is field by field, `Copy.twoSidedWienerLaw_eq` is `rfl`).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.Copy.isBMPath_twoSidedWienerLaw_impl` applied to the explicit binder names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim.Copy

open BouRabeeGwynne HigherDimLQGMetric
open HigherDimLFPP (Rd)
variable {d : ℕ}

/-- The copy `twoSidedWienerLaw` is the law of a standard two-sided Brownian motion (SA#07: proved, GST `isBMPath_id`). -/
theorem isBMPath_twoSidedWienerLaw_impl : IsBMPath (fun ω : C(ℝ, ℝ) => ω) twoSidedWienerLaw :=
  by exact ⟨GMCTilings.isBMPath_id.measurable, GMCTilings.isBMPath_id.gaussian, GMCTilings.isBMPath_id.centered,
    GMCTilings.isBMPath_id.zero, GMCTilings.isBMPath_id.covariance_eq⟩

end LBMHigherDim.Copy
