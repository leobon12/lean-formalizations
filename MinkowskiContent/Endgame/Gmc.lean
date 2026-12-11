import MinkowskiContent.Endgame.Borel
import LBMHigherDim.Frozen.GmcAddFun

/-!
# Deterministic endgame (packet MA-5): `det14` in the measure convention of the frozen `theorem11`

The frozen `theorem11` measures sets with `LBMHigherDim.gmcAddFun γ g f = e^{γ f}·canonGMC γ g` and uses the exponent
`Δ = γ / ξ`. `det14_gmcAddFun` restates `det14` with `µ₀ = canonGMC γ g`, so that `µ_f = gmcAddFun γ g f` literally.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace MinkowskiContent.Endgame

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `gmcAddFun γ g f = e^{ξ (γ/ξ) f} canonGMC γ g` for `ξ ≠ 0`. -/
theorem gmcAddFun_eq_withDensity {ξ γ : ℝ} (hξ : ξ ≠ 0) (g : DistRd d) (f : C(Rd d, ℝ)) :
    LBMHigherDim.gmcAddFun γ g f =
      (LBMHigherDim.canonGMC γ g).withDensity fun x => ENNReal.ofReal (Real.exp (ξ * (γ / ξ) * f x)) := by
  unfold LBMHigherDim.gmcAddFun
  congr 1
  funext x
  rw [mul_div_cancel₀ γ hξ]

/-- **`det14` with `µ₀ = canonGMC γ g`** (so `µ_f = gmcAddFun γ g f` and `Δ = γ/ξ`, exactly the measure and exponent
of the frozen `theorem11`). -/
theorem det14_gmcAddFun {ξ γ c : ℝ} (hξ : 0 < ξ) (hγ : 0 < γ) {g : DistRd d}
    [IsLocallyFiniteMeasure (LBMHigherDim.canonGMC γ g)] {D₀ : ContMetric d} (hL : D₀.IsLength)
    (hplane : ∀ i j m, LBMHigherDim.canonGMC γ g (dyPlane i j m) = 0)
    (hdy : ∀ A : Set (Rd d), IsDyadicUnion A → HasContent D₀ (γ / ξ) c (LBMHigherDim.canonGMC γ g) A)
    (f : C(Rd d, ℝ)) {D₁ : ContMetric d}
    (hW : ∀ z w, weylScale ξ f D₀ z w = ENNReal.ofReal (D₁.1 (z, w)))
    {A : Set (Rd d)} (hA : Bornology.IsBounded A)
    (hfr : LBMHigherDim.gmcAddFun γ g f (frontier A) = 0) :
    HasContent D₁ (γ / ξ) c (LBMHigherDim.gmcAddFun γ g f) A ∧
      HasOpenContent D₁ (γ / ξ) c (LBMHigherDim.gmcAddFun γ g f) A := by
  rw [gmcAddFun_eq_withDensity hξ.ne'] at hfr ⊢
  exact det14 (div_pos hγ hξ) hL hplane hdy f hW hA hfr

end MinkowskiContent.Endgame
