import GMCTilings.Spec.HeldClock

/-!
# Provider of the frozen theorem `ae_measurePCAF_eq_pwClock`

Implementation module of the theorem anchor `GMCTilings/Frozen/AeMeasurePCAFEqPwClock.lean` (packet GST-FROZEN). It declares
`GMCTilings.ae_measurePCAF_eq_pwClock_impl` with the frozen statement verbatim (copied from `GMCTilings/Prototype/Bridges.lean` by
`planning/tools/gen_frozen.py`), proved by `GMCTilings.Spec.ae_measurePCAF_eq_pwClock_proof` (`GMCTilings.Spec.HeldClock`, GST-SPEC (GST-W9)). It imports library modules only, never the anchor.
Sealing (orchestrator): the anchor's body becomes `by exact GMCTilings.ae_measurePCAF_eq_pwClock_impl`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk
variable {d : ℕ}

/-- Bridge 3 of G9, first half: from every start in `D`, PW's PCAF of `2ν|_D` is the killed clock (T5 (I5), Lemma 6.O). -/
theorem ae_measurePCAF_eq_pwClock_impl (hd : 3 ≤ d) {D : Set (Euc d)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {ν : Measure (Euc d)} {δ : ℝ} (hν : IsLocallyDecaying δ ν) {x : Euc d} (hx : x ∈ D) :
    ∀ᵐ ω ∂euclideanWienerLaw d, ∀ s, measurePCAF ((2 : ℝ≥0∞) • ν.restrict D) D (startAt x ω) s = pwClock ν D (startAt x ω) s :=
  by apply GMCTilings.Spec.ae_measurePCAF_eq_pwClock_proof <;> assumption

end GMCTilings
