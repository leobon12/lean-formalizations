import LBMHigherDim.Tidy.SpecDim

/-!
# Provider of the frozen theorem `HasSpecDim.unique`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/HasSpecDimUnique.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.HasSpecDim.unique_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/Spectral.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.HasSpecDim.unique'` (`LBMHigherDim.Tidy.SpecDim`, LBM-TIDY).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.HasSpecDim.unique_impl` applied to the explicit binder names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk
variable {d : ℕ}

/-- At most one `D ≥ 2` qualifies (remark after Definition 2.8 of L3). -/
theorem HasSpecDim.unique_impl {ν : Measure (Euc d)} {x : Euc d} {D D' : ℝ} (hD : 2 ≤ D) (hD' : 2 ≤ D')
    (h : HasSpecDim ν x D) (h' : HasSpecDim ν x D') : D = D' :=
  by exact LBMHigherDim.HasSpecDim.unique' hD hD' h h'

end LBMHigherDim
