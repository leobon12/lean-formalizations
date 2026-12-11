import LBMHigherDim.ConeLBM.Anchors

/-!
# Provider of the frozen theorem `aemeasurable_coneKernel_even`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/AemeasurableConeKernelEven.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.aemeasurable_coneKernel_even_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/TierC.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.aemeasurable_coneKernel_even_proof` (`LBMHigherDim.ConeLBM.Anchors`, LBM-CLBM1 (L49)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.aemeasurable_coneKernel_even_impl` applied to the explicit binder names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)
variable {d : ℕ}

/-- **Support anchor (SV#02)**: the kernel of `coneRadialLaw d κ` (a `bind`) is a.e. measurable under `lgfRadialLaw d` for every
even `d ≥ 2` (GST's frozen `aemeasurable_coneKernel` covers `d ≥ 3`). -/
theorem aemeasurable_coneKernel_even_impl (hd : Even d) (hd2 : 2 ≤ d) {κ : ℝ} (hκ : 0 < κ) :
    AEMeasurable (fun S : C(ℝ, ℝ) => ((GMCTilings.recordMeasure κ S).restrict (Set.Ioc 0 1)).map fun t =>
      GMCTilings.pathShift t S) (GMCTilings.lgfRadialLaw d) :=
  by exact LBMHigherDim.aemeasurable_coneKernel_even_proof hd hd2 hκ

end LBMHigherDim
