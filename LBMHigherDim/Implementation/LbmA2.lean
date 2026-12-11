import LBMHigherDim.LBM.Final

/-!
# Provider of the frozen theorem `lbm_a2`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/LbmA2.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.lbm_a2_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/TierA.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.lbm_a2' LBMHigherDim.lbmAsmInputs` (`LBMHigherDim.LBM.Final`, LBM-ASM, LBM-ASM2 (L46, L48, L51; `lbmAsmInputs`, `LBM/Final.lean`)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.lbm_a2_impl` applied to the explicit binder names.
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

/-- **(a2)** The Revuz formula from every start (Theorem 5.12 (B1), Lemma 5.14). -/
theorem lbm_a2_impl (hγ : Subcritical d γ) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, HasRevuzFormula (pcafClock (lbmGMC d γ (h ω))) (lbmGMC d γ (h ω)) :=
  by exact LBMHigherDim.lbm_a2' LBMHigherDim.lbmAsmInputs hγ hh

end LBMHigherDim
