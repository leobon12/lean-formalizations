import ThickPoints.StatementDefs

/-!
# Step G7: the gain is not erased (first half of Lemma 4.3) — the statement

`x_0, …, x_n` are the points of the moving surface, `ℓ_k = R^{-k}`, `ε = ε₁ / A`. The motion is written with the inverse map:
`x_{k+1} = x_k + ε ℓ_k B_k(x_{k+1}) V_k(x_{k+1})`.
`GoodZero` and `StG7` are those of `SkelRT2.lean`; `StG7General` is the same statement in every normed space.
-/

set_option autoImplicit false
noncomputable section
open PositiveQMetric

namespace ThickPoints.Gf

universe u

/-- **The hypotheses of G7** for the step `k`, with `ℓ` the scale of the step, `a` the point `x_k`, `a'` the point `x_{k+1}`. -/
structure StepData {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (C c A ε ℓ : ℝ) (B D : E → ℝ) (V : E → E) (Λ : E →L[ℝ] ℝ) (a a' : E) : Prop where
  B_bound : ∀ y, |B y| ≤ C * A
  B_lip : ∀ y z, |B y - B z| ≤ C * A / ℓ * ‖y - z‖
  V_bound : ∀ y, ‖V y‖ ≤ C
  V_lip : ∀ y z, ‖V y - V z‖ ≤ C / ℓ * ‖y - z‖
  D_lip : ∀ y z, |D y - D z| ≤ C / ℓ * ‖y - z‖
  D_zero : D a = 0
  Λ_bound : ‖Λ‖ ≤ C / ℓ
  D_taylor : ∀ y, |D y - Λ (y - a)| ≤ C * ‖y - a‖ ^ 2 / ℓ ^ 2
  gain : c / ℓ ≤ Λ (V a)
  move : a' = a + (ε * ℓ * B a') • V a'

/-- **G7 in every normed space.** The constants `R₁`, `ε̄` depend on `C`, `c` only (not on the space, on `n`, on `A`). -/
def StG7General : Prop :=
  ∀ C c : ℝ, 1 ≤ C → 0 < c → ∃ R₁ εbar : ℝ, 2 ≤ R₁ ∧ 0 < εbar ∧
    ∀ R ε₁ A : ℝ, R₁ ≤ R → 0 < ε₁ → ε₁ ≤ εbar → 1 ≤ A →
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) (x : ℕ → E) (B D : ℕ → E → ℝ) (V : ℕ → E → E) (Λ : ℕ → E →L[ℝ] ℝ),
      (∀ k < n, StepData C c A (ε₁ / A) ((R ^ k)⁻¹) (B k) (D k) (V k) (Λ k) (x k) (x (k + 1))) →
      c / 4 * (ε₁ / A) * ∑ k ∈ Finset.range n, B k (x k) ^ 2 ≤ ∑ k ∈ Finset.range n, B k (x n) * D k (x n)

/-- `D(x) = 0` and `D` has at `x` a linear part `Λ` of size `C/ℓ`, quadratic error `C|y-x|²/ℓ²`, with `Λ(v) ≥ c/ℓ`. -/
def GoodZero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (D : E → ℝ) (x v : E) (ℓ C c : ℝ) : Prop :=
  D x = 0 ∧ ∃ Λ : E →L[ℝ] ℝ, ‖Λ‖ ≤ C / ℓ ∧ (∀ y, |D y - Λ (y - x)| ≤ C * ‖y - x‖ ^ 2 / ℓ ^ 2) ∧ c / ℓ ≤ Λ v

/-- G7: later motions do not erase the gain. -/
def StG7 : Prop :=
  ∀ C c : ℝ, 1 ≤ C → 0 < c → ∃ R₁ ε' : ℝ, 2 ≤ R₁ ∧ 0 < ε' ∧ ∀ (d : ℕ) (R ε₁ A : ℝ) (n : ℕ) (x : ℕ → Space d) (B D : ℕ → Space d → ℝ) (V : ℕ → Space d → Space d),
    R₁ ≤ R → 0 < ε₁ → ε₁ ≤ ε' → 1 ≤ A →
    (∀ k < n, (∀ y, |B k y| ≤ C * A) ∧ (∀ y z, |B k y - B k z| ≤ C * A * ‖y - z‖ / R⁻¹ ^ k) ∧
      (∀ y, ‖V k y‖ ≤ C) ∧ (∀ y z, ‖V k y - V k z‖ ≤ C * ‖y - z‖ / R⁻¹ ^ k) ∧ (∀ y z, |D k y - D k z| ≤ C * ‖y - z‖ / R⁻¹ ^ k) ∧
      GoodZero (D k) (x k) (V k (x k)) (R⁻¹ ^ k) C c ∧ x (k + 1) = x k + (ε₁ / A * R⁻¹ ^ k * B k (x (k + 1))) • V k (x (k + 1))) →
    c / 4 * (ε₁ / A) * ∑ k ∈ Finset.range n, B k (x k) ^ 2 ≤ ∑ k ∈ Finset.range n, B k (x n) * D k (x n)

end ThickPoints.Gf
