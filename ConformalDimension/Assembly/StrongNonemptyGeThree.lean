import ConformalDimension.Frozen.ConfDim
import ConformalDimension.Main.NonVacuity

/-!
# Provider of `ConformalDimension.strong_nonempty_ge_three`

Restates the frozen anchor verbatim and proves it by `ConformalDimension.strong_nonempty_ge_three_proof` (module
`ConformalDimension.Main.NonVacuity`, packet PD1): `HigherDimLQGContinuity.prop18` (the γ ↔ ξ parametrization) and
`HigherDimLQGMetric.theorem12` (existence of the strong assignment at Q(ξ)).
-/

set_option autoImplicit false

namespace ConformalDimension

open HigherDimLQGMetric

/-- Provider of `strong_nonempty_ge_three` (exact statement of the frozen anchor). -/
theorem strong_nonempty_ge_three_impl :
    ∀ (d : ℕ) (γ : ℝ), 3 ≤ d → 0 < γ → γ < Real.sqrt (2 * d) →
      ∃ ξ : ℝ, 0 < ξ ∧ distExp d ξ = (d : ℝ) / γ + γ / 2 ∧
        ∃ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D :=
  strong_nonempty_ge_three_proof

end ConformalDimension
