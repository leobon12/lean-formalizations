import ThickPoints.StatementBDefs

/-!
# A short polygon from a crossing: the statement (step L7b)

`r_n = 2^{-n}`, `Q_2 = cube 2`, `𝒜 = crossings d`, `L_ξ(f, P) = passageLength ξ f P`, `min_P f = height f P`.

Extreme cases. `d = 0`: `𝒜` is empty (excluded by `1 ≤ d`). `n = 0`: allowed. `o` cannot be negative, since `z = w` is allowed
in the oscillation bound. The height is a minimum of a continuous function on a compact set, so no default value occurs.
-/

set_option autoImplicit false
noncomputable section
open Set PositiveQMetric
open scoped unitInterval ENNReal

namespace ThickPoints.Lg

/-- **L7b**: a crossing `P` can be replaced by a crossing `P'` of length at most `√d 4^d 2^{dn} r_n e^{-ξ(min_P f - o)}`, if `f`
oscillates by at most `o` at distance `√d r_n` in `Q_2`. The statement is that of `SkelRT6.lean`. -/
def StL7b : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {ξ o : ℝ} (n : ℕ) (f : Space d → ℝ), 0 < ξ → Continuous f → (∀ z ∈ cube 2, ∀ w ∈ cube 2, ‖z - w‖ ≤ √d * (2 : ℝ)⁻¹ ^ n → |f z - f w| ≤ o) →
    ∀ P ∈ crossings d, ∃ P' ∈ crossings d, passageLength ξ f P' ≤ ENNReal.ofReal (√d * 4 ^ d * 2 ^ (d * n) * (2 : ℝ)⁻¹ ^ n * Real.exp (-ξ * (height f P - o)))

/-- The stronger form: `P'` has the ends of `P` and stays at distance `√d r_n` from `P`, and its height is at least `min_P f - o`. -/
def StL7bNear : Prop :=
  ∀ {d : ℕ} {ξ : ℝ}, 0 ≤ ξ → ∀ f : Space d → ℝ, Continuous f → ∀ P : Curve d, (∀ t, P t ∈ cube 2) → ∀ (n : ℕ) (o : ℝ),
    (∀ z ∈ cube 2, ∀ w ∈ cube 2, ‖z - w‖ ≤ √d * (2 : ℝ)⁻¹ ^ n → |f z - f w| ≤ o) →
    ∃ P' : Curve d, P' 0 = P 0 ∧ P' 1 = P 1 ∧ (∀ t, P' t ∈ cube 2 ∧ ∃ s, ‖P' t - P s‖ ≤ √d * (2 : ℝ)⁻¹ ^ n) ∧ height f P - o ≤ height f P' ∧
      passageLength ξ f P' ≤ ENNReal.ofReal (√d * 4 ^ d * 2 ^ (d * n) * (2 : ℝ)⁻¹ ^ n * Real.exp (-ξ * (height f P - o)))

/-- The form for L8b: `A_n^ξ ≥ A_n - o - (d/ξ) t_n - ξ^{-1} log(√d 4^d)`. -/
def StL7bHeight : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {ξ : ℝ}, 0 < ξ → ∀ f : Space d → ℝ, Continuous f → ∀ (n : ℕ) (o : ℝ),
    (∀ z ∈ cube 2, ∀ w ∈ cube 2, ‖z - w‖ ≤ √d * (2 : ℝ)⁻¹ ^ n → |f z - f w| ≤ o) →
    annularHeight f - o - d / ξ * bandTime n - ξ⁻¹ * Real.log (√d * 4 ^ d) ≤ passageHeight ξ n f (crossings d)

end ThickPoints.Lg
