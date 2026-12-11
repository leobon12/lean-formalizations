import LBMHigherDim.LBM.Final

/-!
# Provider of the frozen theorem `lbm_a3_moll`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/LbmA3Moll.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.lbm_a3_moll_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/TierA.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.lbm_a3_moll' LBMHigherDim.lbmAsmInputs` (`LBMHigherDim.LBM.Final`, LBM-ASM, LBM-ASM2 (L46, L48, L51; `lbmAsmInputs`, `LBM/Final.lean`)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.lbm_a3_moll_impl` applied to the explicit binder names.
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

/-- **(a3), mollifier instance (I1)** (SA#03): a.s., for every `ε_k ↓ 0`, the densities `µ * ρ_{ε_k}` satisfy the hypotheses
of (a3). -/
theorem lbm_a3_moll_impl (hγ : Subcritical d γ) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, ∀ εs : ℕ → ℝ, (∀ k, 0 < εs k) → Tendsto εs atTop (𝓝 0) →
      (∀ k, Continuous (mollOf (lbmGMC d γ (h ω)) (εs k))) ∧ (∀ k y, 0 ≤ mollOf (lbmGMC d γ (h ω)) (εs k) y) ∧
      IsVagueLimitSeq (fun k => volume.withDensity fun y => ENNReal.ofReal (mollOf (lbmGMC d γ (h ω)) (εs k) y))
        (lbmGMC d γ (h ω)) ∧
      HasUniformKato (fun k => volume.withDensity fun y => ENNReal.ofReal (mollOf (lbmGMC d γ (h ω)) (εs k) y)) :=
  by exact LBMHigherDim.lbm_a3_moll' LBMHigherDim.lbmAsmInputs hγ hh

end LBMHigherDim
