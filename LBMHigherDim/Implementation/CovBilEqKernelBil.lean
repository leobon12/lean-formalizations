import LBMHigherDim.GMC.Kernel

/-!
# Provider of the frozen theorem `covBil_eq_kernelBil`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/CovBilEqKernelBil.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.covBil_eq_kernelBil_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/GMC.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.covBil_eq_kernelBil'` (`LBMHigherDim.GMC.Kernel`, LBM-GMC2 (L31)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.covBil_eq_kernelBil_impl` applied to the explicit binder names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
variable {d : ℕ}

/-- `covBil` is `∬ K φ ψ` (L1-notes "Covariance of the normalized field"). -/
theorem covBil_eq_kernelBil_impl (hd : 2 ≤ d) (φ ψ : TestRd d) : Copy.covBil φ ψ = kernelBil φ ψ :=
  by exact LBMHigherDim.covBil_eq_kernelBil' hd φ ψ

end LBMHigherDim
