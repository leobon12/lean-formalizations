import GMCTilings.Spec.HeldClock

/-!
# Provider of the frozen theorem `ae_targetPath_eq_stopped_lbmPath`

Implementation module of the theorem anchor `GMCTilings/Frozen/AeTargetPathEqStoppedLbmPath.lean` (packet GST-FROZEN). It declares
`GMCTilings.ae_targetPath_eq_stopped_lbmPath_impl` with the frozen statement verbatim (copied from `GMCTilings/Prototype/Bridges.lean` by
`planning/tools/gen_frozen.py`), proved by `GMCTilings.Spec.ae_targetPath_eq_stopped_lbmPath_proof` (`GMCTilings.Spec.HeldClock`, GST-SPEC (GST-W9)). It imports library modules only, never the anchor.
Sealing (orchestrator): the anchor's body becomes `by exact GMCTilings.ae_targetPath_eq_stopped_lbmPath_impl`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk
variable {d : ℕ}

/-- Bridge 3 of G9, second half: the stopped LBM from `0` is PW's stopped time change, with `μ = 2ν|_D`. The strict increase and
divergence of the clock from `0` are `lbmClock_spec`, and the full support from every start is request Q20. -/
theorem ae_targetPath_eq_stopped_lbmPath_impl (hd : 3 ≤ d) {U D : Set (Euc d)} (hUD : StandingDomains d U D) (h0 : (0 : Euc d) ∈ D)
    {ν : Measure (Euc d)} {δ : ℝ} (hν : IsLocallyDecaying δ ν)
    (hfull : HasFullSupport D (measurePCAF ((2 : ℝ≥0∞) • ν.restrict D) D))
    (hcons : ∀ᵐ ω ∂euclideanWienerLaw d, StrictMono (clock ν ω) ∧ Tendsto (clock ν ω) atTop atTop) :
    ∀ᵐ ω ∂euclideanWienerLaw d,
      targetPath U D (measurePCAF ((2 : ℝ≥0∞) • ν.restrict D) D) 0 ω = stoppedPath U (lbmPath ν ω).path :=
  by apply GMCTilings.Spec.ae_targetPath_eq_stopped_lbmPath_proof <;> assumption

end GMCTilings
