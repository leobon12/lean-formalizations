import ThickPoints.StatementDefs
import ThickPoints.StatementBDefs

/-! The statements of the steps L5a and L7a (Section 10), as in `SkelRT6.lean`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open scoped unitInterval ENNReal

namespace ThickPoints.Lf

/-- "`D_n` is at most of order `c`": `D_n ≤ e^{(c+ε) t_n}` for every `ε > 0` and all large `n`. -/
def AtMost (D : ℕ → ℝ≥0∞) (c : ℝ) : Prop := ∀ ε > 0, ∀ᶠ n : ℕ in atTop, D n ≤ ENNReal.ofReal (Real.exp ((c + ε) * bandTime n))

/-- L5a: from all rational `λ > a` to all real `β`. -/
def StL5a : Prop :=
  ∀ {ξ a M : ℝ} (D : ℝ → ℕ → ℝ≥0∞), 0 < ξ →
    (∀ (β lam : ℝ) (n : ℕ), β ≤ lam → D lam n ≤ D β n ∧ D β n ≤ ENNReal.ofReal (Real.exp (ξ * (lam - β) * (bandTime n + M))) * D lam n) →
    (∀ lam : ℚ, a < lam → AtMost (D lam) (-1 - ξ * a)) → ∀ β : ℝ, AtMost (D β) (-1 - ξ * min a β)

/-- L7a: a path which is not small has at least the length given by its height. -/
def StL7a : Prop :=
  ∀ {d : ℕ} {ξ o r : ℝ} (f : Space d → ℝ) (P : Curve d), 0 < ξ → 0 < r → Continuous f → (∃ s t, 2 * r ≤ ‖P s - P t‖) →
    (∀ (t : I) (w : Space d), ‖P t - w‖ ≤ r → |f (P t) - f w| ≤ o) → ENNReal.ofReal (r * Real.exp (-ξ * (height f P + o))) ≤ passageLength ξ f P

end ThickPoints.Lf
