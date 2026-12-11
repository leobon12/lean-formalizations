import LBMHigherDim.Frozen.CopyConeMap
import HigherDimLFPP.Frozen.Rd
import HigherDimLQGMetric.Frozen.DistOnMeasurableSpace
import HigherDimLQGMetric.Frozen.DistRd
import GMCTilings.Cone.ConeLaw
import Mathlib

/-!
# Provider of the frozen theorem `Copy.measurable_coneMap`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/CopyMeasurableConeMap.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.Copy.measurable_coneMap_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/DMS.lean` by `planning/tools/gen_frozen.py`), proved by `by exact GMCTilings.Cone.measurable_coneMap α` (`('frozen-env', ['GMCTilings.Cone.ConeLaw'])`, LBM-ARCH r5 (L37); `Copy.coneMap_eq` is `rfl`).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.Copy.measurable_coneMap_impl` applied to the explicit binder names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

namespace Copy

variable {d : ℕ}

/-- Measurability certificate of the copy (GMCTilings `measurable_coneMap`). -/
theorem measurable_coneMap_impl (α : ℝ) : Measurable (coneMap (d := d) α) :=
  by exact GMCTilings.Cone.measurable_coneMap α

end Copy

end LBMHigherDim
