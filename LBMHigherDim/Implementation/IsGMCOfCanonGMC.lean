import LBMHigherDim.GMC.L1Phase.IsGMCOf

/-!
# Provider of the frozen theorem `isGMCOf_canonGMC`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/IsGMCOfCanonGMC.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.isGMCOf_canonGMC_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/GMC.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.isGMCOf_canonGMC''` (`LBMHigherDim.GMC.L1Phase.IsGMCOf`, LBM-GMC1 (L43)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.isGMCOf_canonGMC_impl` applied to the explicit binder names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
variable {d : ℕ}

/-- GMC-1/GMC-2 (Corollary L1.9(a), Theorem L1.7(iv)): the canonical map is the spherical-average GMC (Definition L0.5)
of every normalized LGF, for every subcritical GMC parameter. Faithfulness certificate of `canonGMC`. -/
theorem isGMCOf_canonGMC_impl (hd : 2 ≤ d) {α : ℝ} (hα : 0 < α) (hα' : α < Real.sqrt (2 * d)) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsNormalizedLGF h P) :
    IsGMCOf P α h Set.univ fun ω => canonGMC α (h ω) :=
  by exact LBMHigherDim.isGMCOf_canonGMC'' hd hα hα' hh

end LBMHigherDim
