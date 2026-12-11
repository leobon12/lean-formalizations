import LBMHigherDim.LBM.Final

/-!
# Provider of the frozen theorem `lbm_a4`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/LbmA4.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.lbm_a4_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/TierA.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.lbm_a4' LBMHigherDim.lbmAsmInputs` (`LBMHigherDim.LBM.Final`, LBM-ASM, LBM-ASM2 (L46, L48, L51; `lbmAsmInputs`, `LBM/Final.lean`)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.lbm_a4_impl` applied to the explicit binder names.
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

/-- **(a4)** Strict increase and divergence from every start (Theorem 5.12 (B3), (B4)). -/
theorem lbm_a4_impl (hγ : Subcritical d γ) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, ∀ x, ∀ᵐ b ∂(bm x), pcafClock (lbmGMC d γ (h ω)) b 0 = 0 ∧
      (∀ t, pcafClock (lbmGMC d γ (h ω)) b t ≠ ⊤) ∧ Continuous (pcafClock (lbmGMC d γ (h ω)) b) ∧
      StrictMono (pcafClock (lbmGMC d γ (h ω)) b) ∧ Tendsto (pcafClock (lbmGMC d γ (h ω)) b) atTop (𝓝 ⊤) :=
  by exact LBMHigherDim.lbm_a4' LBMHigherDim.lbmAsmInputs hγ hh

end LBMHigherDim
