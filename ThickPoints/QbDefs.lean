import PositiveQMetric.Field.WhiteNoise
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# A rotation which realizes a small change of vectors: the statement (step M2)

`StM2` is that of `SkelRT8.lean` (`Space m` is `EuclideanSpace ℝ (Fin m)`).
Extreme cases: `w = 0` or `B = ∅`: `O = 1`. `m = 0`: `ℝ⁰` is a point of volume one, `κ = a √g(0)`.
`volume (closedBall 0 l)` is finite, so `.real` loses nothing; `g` is integrable, `ψ, w` are continuous and `B` is bounded, so no integral
has a default value.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open PositiveQMetric
open scoped RealInnerProductSpace

namespace ThickPoints.Qb

/-- M2: a rotation which realizes a small change of vectors. -/
def StM2 : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (m : ℕ) (B : Set (Space m)) (w ψ : Space m → E) (a l κ : ℝ) (g : Space m → ℝ),
    MeasurableSet B → Bornology.IsBounded B → Continuous w → Continuous ψ → 0 ≤ a → 0 ≤ l → (∀ v v', |⟪w v, w v'⟫| ≤ a ^ 2) → (∀ v v', l < ‖v - v'‖ → ⟪w v, w v'⟫ = 0) →
    Integrable g → (∀ x, 0 ≤ g x) → (∀ v v', |⟪ψ v, ψ v'⟫| ≤ g (v - v')) → κ = a * √(volume.real (Metric.closedBall (0 : Space m) l) * ∫ x, g x) → κ ≤ 1 / 4 →
    ∃ O : E ≃ₗᵢ[ℝ] E, (∀ h, ‖O h - h‖ ≤ 4 * κ * ‖h‖) ∧ ∀ h, (∀ v ∈ B, ⟪w v, h⟫ = 0) → ‖O h - h - ∫ v in B, ⟪ψ v, h⟫ • w v‖ ≤ 8 * κ ^ 2 * ‖h‖

end ThickPoints.Qb
