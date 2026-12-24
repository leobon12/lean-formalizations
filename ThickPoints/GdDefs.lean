import ThickPoints.StatementDefs

/-!
# One step of the moving surface: the statement (step G5)

`RelGrad` and `StG5` are those of `SkelRT2.lean`. The step replaces (4.4) and (4.7) of the paper.
`fderiv ℝ f x` is the derivative `Df(x)`, with the operator norm; Lean's value `0` at points without a derivative
never matters, since differentiability is part of `RelGrad` and a hypothesis on `Q`.
Extreme cases: for `d = 0` no `f` has a nonzero derivative, so `RelGrad f _` is false and the statement is empty.
`Q = 0` gives `Ψ = id`. For a linear `f ≠ 0`, `RelGrad f ρ` holds for every `ρ` (`relGrad_linear` in `GdMain.lean`).
-/

set_option autoImplicit false
noncomputable section
open PositiveQMetric

namespace ThickPoints.Gd

/-- `f` has a gradient without zeros, which is Lipschitz at distance `ρ` relative to its own size: `‖Df(y) - Df(x)‖ ≤ ‖Df(x)‖ ‖y - x‖/ρ`. -/
structure RelGrad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (ρ : ℝ) : Prop where
  diff : Differentiable ℝ f
  ne_zero : ∀ x, fderiv ℝ f x ≠ 0
  lip : ∀ x y, ‖y - x‖ ≤ ρ → ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ ‖fderiv ℝ f x‖ * (‖y - x‖ / ρ)

/-- G5: the defining function after one step. -/
def StG5 : Prop :=
  ∀ (d : ℕ) (f : Space d → ℝ) (Q : Space d → Space d) (ℓ R : ℝ), 0 < ℓ → 4 ≤ R → RelGrad f (R * ℓ) → Differentiable ℝ Q →
    (∀ x, ‖fderiv ℝ Q x‖ ≤ 1 / 8) → (∀ x y, ‖fderiv ℝ Q y - fderiv ℝ Q x‖ ≤ ‖y - x‖ / (8 * ℓ)) →
    Function.Bijective (fun x => x - Q x) ∧ (∀ x y, ‖x - y‖ ≤ 2 * ‖(x - Q x) - (y - Q y)‖) ∧ RelGrad (fun x => f (x - Q x)) ℓ

end ThickPoints.Gd
