import LBMHigherDim.TimeChange.Spectral.LBM

/-!
# The named input of block TC (part b), if any (packet LBM-L2A)

`L2AGreenInput d` is **Lemma L2A.4** for the LBM: for `ν` satisfying Hypothesis L2A.1, the killed Green kernel of the LBM is
`G_R(x,y) ν(dy)`: `E_x ∫_0^{e_D(X)} h(X_t) dt = ∫ G_R(x,y) h(y) ν(dy)` for every `R > 0`, `x` and Borel `h ≥ 0`.
It is the only place where the time change enters the spectral argument (blueprint L2A, scope (i)).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory

namespace LBMHigherDim.Spectral

open BouRabeeGwynne ParameterizedWalk

/-- **Lemma L2A.4** for every measure satisfying Hypothesis L2A.1. -/
def L2AGreenInput (d : ℕ) : Prop :=
  ∀ ν : Measure (Euc d), ∀ hν : IsTCMeasure ν, haveI := hν.1.1; HasGreenIdentity (tcKernel ν) ν

end LBMHigherDim.Spectral
