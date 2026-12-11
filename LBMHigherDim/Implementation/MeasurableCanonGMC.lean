import LBMHigherDim.GMC.Canon

/-!
# Provider of the frozen theorem `measurable_canonGMC`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/MeasurableCanonGMC.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.measurable_canonGMC_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/GMC.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.measurable_canonGMC'` (`LBMHigherDim.GMC.Canon`, LBM-GMC2 (L31)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.measurable_canonGMC_impl` applied to the explicit binder names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
variable {d : ℕ}

/-- The canonical map is measurable (cylinder σ-algebra → Giry σ-algebra) (Theorem L1.22(a)). -/
theorem measurable_canonGMC_impl (α : ℝ) : Measurable (canonGMC (d := d) α) :=
  by exact LBMHigherDim.measurable_canonGMC' α

end LBMHigherDim
