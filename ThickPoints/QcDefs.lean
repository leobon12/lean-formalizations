import ThickPoints.StatementDefs
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! Step M3, the statement, as in `SkelRT8.lean`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open PositiveQMetric
open scoped SchwartzMap

namespace ThickPoints.Qc

/-- The same sum with an interval integral, used in the proofs: `φ(x) = Σ_a ∫_r^1 β_a(s) ∫ χ_a(x - y) k(y/s) dy ds`. -/
def mix {m n : ℕ} (r : ℝ) (k : Space m → ℝ) (β : Fin n → ℝ → ℝ) (χ : Fin n → 𝓢(Space m, ℝ)) (x : Space m) : ℝ :=
  ∑ a, ∫ s in r..1, β a s * ∫ y, χ a (x - y) * k (s⁻¹ • y)

/-- M3: an approximate identity from dilations of one function. -/
def StM3 : Prop :=
  ∀ (m : ℕ) (r : ℝ) (k : Space m → ℝ), 1 ≤ m → 0 < r → r < 1 → Continuous k → HasCompactSupport k → (∀ x, k (-x) = k x) → ∫ x, k x ≠ 0 → ∀ ε > 0,
    ∃ (J : ℕ) (β : Fin J → ℝ → ℝ) (χ : Fin J → SchwartzMap (Space m) ℝ), (∀ a, Continuous (β a)) ∧ ∃ φ : Space m → ℝ,
      (∀ x, φ x = ∑ a, ∫ s in Ioo r 1, β a s * ∫ y, χ a (x - y) * k (s⁻¹ • y)) ∧ Integrable φ ∧ ∫ x, φ x = 1 ∧ ∫ x, |φ x| * min 1 (√‖x‖) ≤ ε

end ThickPoints.Qc
