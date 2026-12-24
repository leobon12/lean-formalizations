import ThickPoints.StatementDefs
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Step M1: the statement, as in `SkelRT8.lean`. -/

set_option autoImplicit false
noncomputable section
open PositiveQMetric

namespace ThickPoints.Qa

/-- The exponent `∞` of smooth functions. -/
abbrev sm : WithTop ℕ∞ := ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- `f` is smooth and `‖D^j f‖ ≤ B` for `j ≤ k`. -/
def CkBound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (f : E → F) (B : ℝ) : Prop :=
  ContDiff ℝ sm f ∧ ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B

/-- M1: corrugation. -/
def StM1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ (B : ℕ → ℝ) (ε : ℝ), 0 < ε → ∃ W : ℝ, ∀ N : Space m → Space m →L[ℝ] Space m, ContDiff ℝ sm N → (∀ u, ContinuousLinearMap.adjoint (N u) = N u) → (∀ u, ‖N u‖ ≤ 1) →
    (∀ j, 1 ≤ j → ∀ u, ‖iteratedFDeriv ℝ j N u‖ ≤ B j) →
    ∃ (w : Space m → ℝ) (τ : Space m → Space m), CkBound 5 w W ∧ CkBound 5 τ W ∧
      ∀ u, ‖(innerSL ℝ (gradient w u)).smulRight (gradient w u) + fderiv ℝ τ u + ContinuousLinearMap.adjoint (fderiv ℝ τ u) + N u - (4 * (m : ℝ)) • (1 : Space m →L[ℝ] Space m)‖ ≤ ε

end ThickPoints.Qa
