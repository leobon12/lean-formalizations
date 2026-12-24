import ThickPoints.StatementDefs

/-!
# Step M12: the statement

`IsPull` and `StM12` are those of `SkelRT8.lean`.

`Ψ : ℝ^d → ℝ^d` is `C¹`, bijective, with invertible derivative everywhere. Then there is a linear isometry `U` of `𝓗 = L²(ℝ × ℝ^d)` (`WhiteNoiseIndex d`: first the scale `s`, then the point `y`) with `(Uf)(s,y) = |det DΨ(y)|^{1/2} f(s,Ψ(y))` for almost every `(s,y)`.

The equality is between functions on `ℝ × ℝ^d` up to null sets, as elements of `𝓗` are; it does not depend on the representative of `f`, since `(s,y) ↦ (s,Ψ(y))` pulls null sets back to null sets (`Qf.quasiMeasurePreserving_pull`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open PositiveQMetric

namespace ThickPoints.Qf

/-- `U` is the pull-back `(Uf)(s,y) = |det DΨ(y)|^(1/2) f(s,Ψ(y))`. -/
def IsPull {d : ℕ} (Ψ : Space d → Space d) (U : WhiteNoiseIndex d →ₗᵢ[ℝ] WhiteNoiseIndex d) : Prop :=
  ∀ f : WhiteNoiseIndex d, (U f : ℝ × Space d → ℝ) =ᵐ[volume] fun p => √|(fderiv ℝ Ψ p.2).det| * f (p.1, Ψ p.2)

/-- M12: pull-back of the noise. -/
def StM12 : Prop :=
  ∀ (d : ℕ) (Ψ : Space d → Space d), ContDiff ℝ 1 Ψ → Function.Bijective Ψ → (∀ y, (fderiv ℝ Ψ y).det ≠ 0) → ∃ U : WhiteNoiseIndex d →ₗᵢ[ℝ] WhiteNoiseIndex d, IsPull Ψ U

end ThickPoints.Qf
