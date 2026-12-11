import LBMHigherDim.Spectral.Discharge
import LBMHigherDim.Spectral.Estimates.Inputs

/-!
# LBM-SPEC2's named input `SpecKernelStatement d` from Lemma L3.8

`specKernelStatement_of`: Lemma 5.16 (`lintegral_psiKernel`, `measurable_psiKernel`) and Corollary L3.9(b)
(`ae_forall_lintegral_heatKernel_eq`) give SPEC2's `SpecKernelStatement d` for every measure satisfying Hypothesis L2A.1,
from `PastRevuzInput d` (Lemma L3.8).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

variable {d : ℕ}

/-- SPEC2's `SpecKernelStatement d` from Lemma L3.8. -/
theorem specKernelStatement_of (hd : 2 ≤ d) (hPR : PastRevuzInput d) : SpecKernelStatement d := by
  intro ν hν
  have := hν.1.1
  have hPRν := hPR ν hν.isAdmissible
  refine ⟨fun x ψ f hψ hf => ⟨measurable_psiKernel ν hψ, lintegral_psiKernel hd hν hPRν x hψ hf⟩,
    fun p hp hpk x => ?_⟩
  filter_upwards [ae_forall_lintegral_heatKernel_eq hd hν hPRν hp hpk x] with y hy χ _
  exact hy (psiChi χ) (measurable_psiChi χ)

end LBMHigherDim
