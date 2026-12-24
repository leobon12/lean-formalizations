import AlmostSureLFPP.ChgMain
import AlmostSureLFPP.SkelE

/-!
# The steps E3, E2 (exponents) and D6 (the charge)

The statements are in `SkelE.lean` (`Skel.StE3`, `Skel.StE2`) and `NzrCharge.lean` (`Nzr.ChargeEq`, `Nzr.ChargePlane`).
Only the definitions of `SkelE.lean` are used, none of its open theorems.
-/

set_option autoImplicit false
noncomputable section
open Set PositiveQMetric

namespace AlmostSureLFPP.Chg

theorem nE3 (d : ℕ) : Skel.StE3 d := fun hd K ψ ϱ a b hψ ha hab => by
  have := (HigherDimLQGMetric.normLGFLaw_spec d (by omega)).1
  exact Exp.exponent ⟨hψ, .inl ⟨hd, K, rfl⟩⟩ (HigherDimLQGMetric.normLGFLaw_spec d (by omega)).2.1 ϱ ha hab

theorem nE2 : Skel.StE2 := fun ψ hψ q hq ϱ a b ha hab =>
  Exp.exponent ⟨hψ, .inr ⟨rfl, hq⟩⟩ (HigherDimLQGMetric.normLGFLaw_spec 2 le_rfl).2.1 ϱ ha hab

theorem chargeEq (d : ℕ) : Nzr.ChargeEq d := fun hd _ hψ ϱ _ ha ha' K => lfppCharge_eq_setCharge hd hψ ϱ ha ha' K

theorem chargePlane : Nzr.ChargePlane := fun hψ ϱ _ ha ha' => lfppCharge_plane hψ ϱ ha ha'

end AlmostSureLFPP.Chg
