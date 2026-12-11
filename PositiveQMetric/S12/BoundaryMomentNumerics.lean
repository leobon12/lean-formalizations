import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Choice of the boundary-link moment exponent

SV-12.6, equation (12.8), paper p. 47, text lines 2480–2494. The exponent
is `p * (ξ * Q - η) - p² * ξ²`; this numerical step uses only positivity
of `ξ`, `Q`, and the available point-moment order.
-/

set_option autoImplicit false
noncomputable section

namespace PositiveQMetric

/-- The boundary-port calculation can use one positive moment order below
both one and half the available point-moment order. Its decay is strictly
positive already under `Q > 0`. -/
theorem exists_boundary_moment_exponents {ξ Q q : ℝ}
    (hξ : 0 < ξ) (hQ : 0 < Q) (hq : 0 < q) :
    ∃ p β : ℝ, 0 < p ∧ p ≤ 1 ∧ 2 * p ≤ q ∧
      p * ξ ^ 2 ≤ ξ * Q / 4 ∧
      β = p * (ξ * Q - ξ * Q / 4) - p ^ 2 * ξ ^ 2 ∧
      p * ξ * Q / 2 ≤ β ∧ 0 < β := by
  let p := min 1 (min (q / 2) (ξ * Q / (4 * ξ ^ 2)))
  have hp : 0 < p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := min_le_left _ _
  have hpq : p ≤ q / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hps : p ≤ ξ * Q / (4 * ξ ^ 2) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hsmall : p * ξ ^ 2 ≤ ξ * Q / 4 := by
    have hden : 0 < 4 * ξ ^ 2 := by positivity
    have h := (le_div_iff₀ hden).mp hps
    nlinarith
  let β := p * (ξ * Q - ξ * Q / 4) - p ^ 2 * ξ ^ 2
  have hβ : p * ξ * Q / 2 ≤ β := by
    have h := mul_le_mul_of_nonneg_left hsmall hp.le
    dsimp [β]
    nlinarith
  exact ⟨p, β, hp, hp1, by linarith, hsmall, rfl, hβ,
    lt_of_lt_of_le (by positivity) hβ⟩

end PositiveQMetric

#print axioms PositiveQMetric.exists_boundary_moment_exponents
