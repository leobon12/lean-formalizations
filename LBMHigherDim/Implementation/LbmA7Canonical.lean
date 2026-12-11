import LBMHigherDim.LBM.Final

/-!
# Provider of the frozen theorem `lbm_a7_canonical`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/LbmA7Canonical.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.lbm_a7_canonical_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/TierA.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.lbm_a7_canonical' LBMHigherDim.lbmAsmInputs` (`LBMHigherDim.LBM.Final`, LBM-ASM, LBM-ASM2 (L46, L48, L51; `lbmAsmInputs`, `LBM/Final.lean`)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.lbm_a7_canonical_impl` applied to the explicit binder names.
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

/-- **(a7)(ii′)**, corollary (ruling L19 (1)): the strong Markov property of the law family on the canonical path space. -/
theorem lbm_a7_canonical_impl (hγ : Subcritical d γ) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, (∀ x, AEMeasurable (GMCTilings.lbmPath (lbmGMC d γ (h ω))) (bm x)) ∧
      IsStrongMarkovFamily (lbmLawFrom (lbmGMC d γ (h ω))) :=
  by exact LBMHigherDim.lbm_a7_canonical' LBMHigherDim.lbmAsmInputs hγ hh

end LBMHigherDim
