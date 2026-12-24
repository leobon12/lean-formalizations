import ThickPoints.StatementDefs

/-!
# Step H6: the grid of a quantitative Kolmogorov bound at a small mesh

The bound is `RT7.StH6`, proved in `MgKolmMain.lean`.
-/

set_option autoImplicit false
open MeasureTheory
open PositiveQMetric (Space)

namespace ThickPoints.He

/-- The grid `{-1 + 2j/n : 0 ≤ j ≤ n}^k`, `n ≥ 1`. -/
def grid (k n : ℕ) : Set (Space k) := {v | ∀ i, ∃ j : ℕ, j ≤ n ∧ v i = -1 + 2 * (j : ℝ) / n}

end ThickPoints.He
