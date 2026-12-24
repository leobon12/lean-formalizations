import NonposCharge.Defs.Crossing

/-!
# L3b: the coarse field near a fixed point. Statement

`StL3b` is the one of `SkelRT6.lean`. `S.H 0 k` is the band `H_{0,k}` of the library, `‖·‖` the Euclidean norm. For `R < 0` the statement says nothing.
-/

set_option autoImplicit false
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge

namespace ThickPoints.Ld

/-- L3b: near a fixed point all coarse fields are `o(n)`. -/
def StL3b : Prop :=
  ∀ {d : ℕ} [NeZero d] (K : NoiseKernel d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (x : Space d) (R : ℝ),
    ∀ᵐ ω ∂P, ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ k ≤ n, ∀ z : Space d, ‖z - x‖ ≤ R * (2 : ℝ)⁻¹ ^ k → |S.H 0 k z ω| ≤ δ * n

end ThickPoints.Ld
