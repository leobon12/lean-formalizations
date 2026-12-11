import LBMHigherDim.ConeLBM.Anchors

/-!
# Provider of the frozen theorem `aemeasurable_firstPassageShift_even`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/AemeasurableFirstPassageShiftEven.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.aemeasurable_firstPassageShift_even_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/TierC.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.aemeasurable_firstPassageShift_even_proof` (`LBMHigherDim.ConeLBM.Anchors`, LBM-CLBM1 (L49)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.aemeasurable_firstPassageShift_even_impl` applied to the explicit binder names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)
variable {d : ℕ}

/-- **Support anchor (SV#02)**: the first-passage recentring is a.e. measurable under `lgfRadialLaw d` for every even
`d ≥ 2` (GST's frozen `aemeasurable_firstPassageShift` covers `d ≥ 3`; `d = 2` via `lgfRadialLaw_two`), so
`firstPassageLaw d κ b` in `IsFirstPassageLimit` is a genuine push-forward. -/
theorem aemeasurable_firstPassageShift_even_impl (hd : Even d) (hd2 : 2 ≤ d) {κ : ℝ} (hκ : 0 < κ) (b : ℝ) :
    AEMeasurable (fun S : C(ℝ, ℝ) => GMCTilings.pathShift (GMCTilings.firstPassage κ S b) S) (GMCTilings.lgfRadialLaw d) :=
  by exact LBMHigherDim.aemeasurable_firstPassageShift_even_proof hd hd2 hκ b

end LBMHigherDim
