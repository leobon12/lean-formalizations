import LBMHigherDim.GMC.Ident.Inputs

/-!
# Provider of the frozen theorem `ae_canonGMC_eq_gmc`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/AeCanonGMCEqGmc.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.ae_canonGMC_eq_gmc_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/GMC.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.ae_canonGMC_eq_gmc'` (`LBMHigherDim.GMC.Ident.Inputs`, LBM-GMC2B (L33)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.ae_canonGMC_eq_gmc_impl` applied to the explicit binder names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
variable {d : ℕ}

/-- **Bridge to GMCTilings (ruling L14 (2), L7).** On GST's range the canonical map agrees a.s. with GST's `gmc`. -/
theorem ae_canonGMC_eq_gmc_impl (hd : 3 ≤ d) {β : ℝ} (hβ : 0 < β) (hβ' : β ^ 2 + 2 < d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, canonGMC β (h ω) = GMCTilings.gmc β (h ω) :=
  by exact LBMHigherDim.ae_canonGMC_eq_gmc' hd hβ hβ' hh

end LBMHigherDim
