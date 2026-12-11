import LBMHigherDim.Sphere.TwoDim

/-!
# Provider of the frozen theorem `lgfRadialLaw_two`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/LgfRadialLawTwo.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.lgfRadialLaw_two_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/TierC.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.lgfRadialLaw_two'` (`LBMHigherDim.Sphere.TwoDim`, LBM-SPHERE (L45)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.lgfRadialLaw_two_impl` applied to the explicit binder names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)
variable {d : ℕ}

/-- The `d = 2` law lemma (Lemma L4.8(e), Remark L4.18; R2-L4#11 (iv)): the radial process of the normalized planar LGF is a
standard two-sided Brownian motion. Needed by Theorems C, D at `d = 2` (GMCTilings' radial-law lemmas assume `d ≥ 3`). -/
theorem lgfRadialLaw_two_impl : GMCTilings.lgfRadialLaw 2 = Copy.twoSidedWienerLaw :=
  by exact LBMHigherDim.lgfRadialLaw_two'

end LBMHigherDim
