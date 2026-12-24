import ThickPoints.GdDefs
import ThickPoints.GfDefs

/-!
# One step: drift function and direction; cutoff families: the statements (steps G6, G6b)

`IsCutoffs`, `dirField`, `driftFun`, `StG6`, `StG6b` are those of `SkelRT2.lean`. `RelGrad` is the one of
step G5 (`ThickPoints.Gd`), `GoodZero` the one of step G7 (`ThickPoints.Gf`), with the same bodies, so that the
three steps fit together. The step replaces (4.5), (4.6) of the paper.

Extreme cases. `J = ∅`: `V = 0`, `D = 0`, and (iii) is empty. `d = 0`: no `f` has a nonzero derivative, G6 is empty; in G6b the
only point is covered. `C₀ < 0`: there is no cutoff family unless `J = ∅`. All derivatives are derivatives of differentiable functions
and `∇f(c_j) ≠ 0`, so no default value (`fderiv = 0`, division by `0`) occurs. `ncard` is of subsets of a finite type.
-/

set_option autoImplicit false
noncomputable section
open Set
open PositiveQMetric

namespace ThickPoints.Ge

open ThickPoints.Gd (RelGrad)
open ThickPoints.Gf (GoodZero)

/-- A finite family of cutoffs `χ_j` of scale `ℓ`, supported in the balls `B(c_j, ℓ)`, with bounded overlap. -/
structure IsCutoffs {d : ℕ} {J : Type} [Fintype J] (χ : J → Space d → ℝ) (c : J → Space d) (ℓ C : ℝ) (N₁ : ℕ) : Prop where
  diff : ∀ j, Differentiable ℝ (χ j)
  mem : ∀ j x, χ j x ∈ Icc (0 : ℝ) 1
  supp : ∀ j x, χ j x ≠ 0 → ‖x - c j‖ ≤ ℓ
  deriv_le : ∀ j x, ‖fderiv ℝ (χ j) x‖ ≤ C / ℓ
  deriv_lip : ∀ j x y, ‖fderiv ℝ (χ j) y - fderiv ℝ (χ j) x‖ ≤ C * ‖y - x‖ / ℓ ^ 2
  overlap : ∀ x, Set.ncard {j | ‖x - c j‖ ≤ 2 * ℓ} ≤ N₁

/-- The direction `V = Σ_j χ_j ∇f(c_j)/|∇f(c_j)|`. -/
def dirField {d : ℕ} {J : Type} [Fintype J] (χ : J → Space d → ℝ) (c : J → Space d) (f : Space d → ℝ) (x : Space d) : Space d :=
  ∑ j, χ j x • (‖gradient f (c j)‖⁻¹ • gradient f (c j))

/-- The function `D = Σ_j χ_j sin(f/(ℓ |∇f(c_j)|))`. -/
def driftFun {d : ℕ} {J : Type} [Fintype J] (χ : J → Space d → ℝ) (c : J → Space d) (ℓ : ℝ) (f : Space d → ℝ) (x : Space d) : ℝ :=
  ∑ j, χ j x * Real.sin (f x / (ℓ * ‖gradient f (c j)‖))

/-- G6: the direction `V` and the function `D` of one step. -/
def StG6 : Prop :=
  ∀ (d : ℕ) (C₀ : ℝ) (N₁ : ℕ), ∃ C : ℝ, 1 ≤ C ∧ ∀ (J : Type) [Fintype J] (χ : J → Space d → ℝ) (c : J → Space d) (f : Space d → ℝ) (ℓ R : ℝ), 0 < ℓ → 8 ≤ R →
    IsCutoffs χ c ℓ C₀ N₁ → RelGrad f (R * ℓ) →
    (Differentiable ℝ (dirField χ c f) ∧ (∀ x, ‖dirField χ c f x‖ ≤ C) ∧ (∀ x, ‖fderiv ℝ (dirField χ c f) x‖ ≤ C / ℓ) ∧
      ∀ x y, ‖fderiv ℝ (dirField χ c f) y - fderiv ℝ (dirField χ c f) x‖ ≤ C * ‖y - x‖ / ℓ ^ 2) ∧
    ((∀ x, |driftFun χ c ℓ f x| ≤ C) ∧ (∀ x y, |driftFun χ c ℓ f y - driftFun χ c ℓ f x| ≤ C * ‖y - x‖ / ℓ) ∧
      ∀ j x y, |χ j y * driftFun χ c ℓ f y - χ j x * driftFun χ c ℓ f x| ≤ C * ‖y - x‖ / ℓ) ∧
    ∀ x, f x = 0 → (∃ j, χ j x = 1) → GoodZero (driftFun χ c ℓ f) x (dirField χ c f x) ℓ C (1 / 2)

/-- G6b: cutoff families exist, with constants independent of the scale, and one index set for all scales in `[ℓ₀,1]`. -/
def StG6b : Prop :=
  ∀ d : ℕ, ∃ (C₀ : ℝ) (N₁ : ℕ), ∀ r ℓ₀ : ℝ, 0 < r → 0 < ℓ₀ → ℓ₀ ≤ 1 → ∃ (J : Type) (_ : Fintype J), ∀ ℓ ∈ Icc ℓ₀ 1,
    ∃ (χ : J → Space d → ℝ) (c : J → Space d), IsCutoffs χ c ℓ C₀ N₁ ∧ ∀ x, ‖x‖ ≤ r → ∃ j, χ j x = 1

end ThickPoints.Ge
