import LBMHigherDim.Frozen.CopyMaPath
import BouRabeeGwynne.PaperObjects
import HigherDimLFPP.Frozen.Rd
import HigherDimLQGMetric.Frozen.DistRd
import GMCTilings.Field.MovingAverageLaw
import Mathlib

/-!
# Provider of the frozen theorem `Copy.measurable_maPath`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/CopyMeasurableMaPath.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.Copy.measurable_maPath_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/Defs.lean` by `planning/tools/gen_frozen.py`), proved by `by exact GMCTilings.measurable_maPath d` (`('frozen-env', ['GMCTilings.Field.MovingAverageLaw'])`, LBM-ARCH r4 (SV#03); `Copy.maPath_eq` is `rfl`).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.Copy.measurable_maPath_impl` applied to the explicit binder names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim.Copy

open BouRabeeGwynne HigherDimLQGMetric
open HigherDimLFPP (Rd)
variable {d : ℕ}

/-- Measurability certificate of the copy (SV#03; GST `measurable_maPath`). -/
theorem measurable_maPath_impl (d : ℕ) : Measurable (maPath d) :=
  by exact GMCTilings.measurable_maPath d

end LBMHigherDim.Copy
