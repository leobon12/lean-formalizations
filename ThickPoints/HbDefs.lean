import ThickPoints.StatementDefs

/-!
# H1: a smooth compactly supported kernel with derivative bounds uniform in the dimension — statement

`StH1` is the statement of `SkelRT7.lean`: there is an absolute constant `C ≥ 1` such that for every `d ≥ 1` there is an admissible kernel `K` on `ℝ^d`,
zero outside the closed unit ball, with `d/4 ≤ ∫ (∂_e K)² ≤ C d` for every unit vector `e` and `∫ (∂_v ∂_e K)² ≤ C d²` for all unit vectors `v`, `e`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory PositiveQMetric

namespace ThickPoints.Hb

/-- `∂_e K (x)`. -/
def dK {d : ℕ} (K : Space d → ℝ) (e x : Space d) : ℝ := fderiv ℝ K x e

/-- H1. Smooth compactly supported kernels with derivative bounds of the right order in `d`. -/
def StH1 : Prop := ∃ C : ℝ, 1 ≤ C ∧ ∀ d : ℕ, 1 ≤ d → ∃ K : Space d → ℝ, HigherDimLFPP.IsLFPPKernel K ∧ (∀ x, 1 < ‖x‖ → K x = 0) ∧
  (∀ e, ‖e‖ = 1 → (d : ℝ) / 4 ≤ ∫ x, dK K e x ^ 2 ∧ ∫ x, dK K e x ^ 2 ≤ C * d) ∧
  ∀ v e, ‖v‖ = 1 → ‖e‖ = 1 → ∫ x, dK (dK K e) v x ^ 2 ≤ C * d ^ 2

end ThickPoints.Hb
