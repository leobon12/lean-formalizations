import LBMHigherDim.LBM.Final

/-!
# Provider of the frozen theorem `lbm_a8`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/LbmA8.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.lbm_a8_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/TierA.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.lbm_a8' LBMHigherDim.lbmAsmInputs` (`LBMHigherDim.LBM.Final`, LBM-ASM, LBM-ASM2 (L46, L48, L51; `lbmAsmInputs`, `LBM/Final.lean`)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.lbm_a8_impl` applied to the explicit binder names.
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

/-- **(a8)** The Liouville heat kernel (Proposition 2.5, corrected: every `t > 0`; jointly Borel in `(t, x, y)`). The first
conjunct (SV#01) makes `Law_{P_x}(X)` a genuine push-forward: `X` is a `P_x`-a.e. measurable function of `B`. -/
theorem lbm_a8_impl (hγ : Subcritical d γ) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, (∀ x, AEMeasurable (GMCTilings.lbmPath (lbmGMC d γ (h ω))) (bm x)) ∧
      HasHeatKernel (lbmLawFrom (lbmGMC d γ (h ω))) (lbmGMC d γ (h ω)) :=
  by exact LBMHigherDim.lbm_a8' LBMHigherDim.lbmAsmInputs hγ hh

end LBMHigherDim
