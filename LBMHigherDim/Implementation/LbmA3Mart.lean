import LBMHigherDim.LBM.Final

/-!
# Provider of the frozen theorem `lbm_a3_mart`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/LbmA3Mart.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.lbm_a3_mart_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/TierA.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.lbm_a3_mart' LBMHigherDim.lbmAsmInputs` (`LBMHigherDim.LBM.Final`, LBM-ASM, LBM-ASM2 (L46, L48, L51; `lbmAsmInputs`, `LBM/Final.lean`)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.lbm_a3_mart_impl` applied to the explicit binder names.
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

/-- **(a3), every Gaussian martingale approximation** (Definition L1.10a; ruling L14 (1)). -/
theorem lbm_a3_mart_impl (hγ : Subcritical d γ) (hh : IsNormalizedLGF h P) {ℱ : ℕ → MeasurableSpace Ω}
    {hn : ℕ → Ω → Rd d → ℝ} (happ : IsGaussMartApprox P h ℱ hn) :
    ∀ᵐ ω ∂P, (∀ k, Continuous (martDensity P (GMCTilings.alpha d γ) hn k ω)) ∧
      IsVagueLimitSeq (fun k => volume.withDensity fun y => ENNReal.ofReal (martDensity P (GMCTilings.alpha d γ) hn k ω y))
        (lbmGMC d γ (h ω)) ∧
      HasUniformKato (fun k => volume.withDensity fun y => ENNReal.ofReal (martDensity P (GMCTilings.alpha d γ) hn k ω y)) :=
  by exact LBMHigherDim.lbm_a3_mart' LBMHigherDim.lbmAsmInputs hγ hh happ

end LBMHigherDim
