import LBMHigherDim.LBM.Final

/-!
# Provider of the frozen theorem `lbm_a3_gs`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/LbmA3Gs.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.lbm_a3_gs_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/TierA.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.lbm_a3_gs' LBMHigherDim.lbmAsmInputs` (`LBMHigherDim.LBM.Final`, LBM-ASM, LBM-ASM2 (L46, L48, L51; `lbmAsmInputs`, `LBM/Final.lean`)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.lbm_a3_gs_impl` applied to the explicit binder names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d} {γ : ℝ}

/-- **(a3), Gram–Schmidt instance** (ruling L14 (1)): a.s. the densities `ϱ_{(k)}` of (5.9) for the covariance Gram–Schmidt
approximation satisfy the hypotheses of (a3). -/
theorem lbm_a3_gs_impl (hγ : Subcritical d γ) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, (∀ k, Continuous (gsDensity (GMCTilings.alpha d γ) k (h ω))) ∧ (∀ k y, 0 ≤ gsDensity (GMCTilings.alpha d γ) k (h ω) y) ∧
      IsVagueLimitSeq (fun k => gsGMC (GMCTilings.alpha d γ) k (h ω)) (lbmGMC d γ (h ω)) ∧
      HasUniformKato (fun k => gsGMC (GMCTilings.alpha d γ) k (h ω)) :=
  by exact LBMHigherDim.lbm_a3_gs' LBMHigherDim.lbmAsmInputs hγ hh

end LBMHigherDim
