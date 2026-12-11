import LBMHigherDim.GMC.Martingale

/-!
# Provider of the frozen theorem `ae_isVagueLimitSeq_gsGMC`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/AeIsVagueLimitSeqGsGMC.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.ae_isVagueLimitSeq_gsGMC_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/GMC.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.ae_isVagueLimitSeq_gsGMC'` (`LBMHigherDim.GMC.Martingale`, LBM-GMC2 (L31)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.ae_isVagueLimitSeq_gsGMC_impl` applied to the explicit binder names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
variable {d : ℕ}

/-- GMC-1 (martingale form, Prop L1.10 with Lévy upward): a.s. the Gram–Schmidt measures converge vaguely to `Ψ_α(h)`. -/
theorem ae_isVagueLimitSeq_gsGMC_impl (hd : 2 ≤ d) {α : ℝ} (hα : 0 < α) (hα' : α < Real.sqrt (2 * d)) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, IsVagueLimitSeq (fun n => gsGMC α n (h ω)) (canonGMC α (h ω)) :=
  by exact LBMHigherDim.ae_isVagueLimitSeq_gsGMC' hd hα hα' hh

end LBMHigherDim
