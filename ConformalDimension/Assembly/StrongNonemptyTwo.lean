import ConformalDimension.Frozen.ConfDim
import ConformalDimension.Main.NonVacuityTwo

/-!
# Provider of `ConformalDimension.strong_nonempty_two`

Restates the frozen anchor verbatim and proves it by `ConformalDimension.strong_nonempty_two_proof` (module
`ConformalDimension.Main.NonVacuityTwo`, packet PD4): Gwynne–Miller's strong γ-LQG metric (existence half of
`LQGMetric.theorem12_proved`) transported from ℂ to ℝ² (`Planar.isStrongExpMetric_transport`), and `LQGMetric.GM.xiGamma_pos`.
-/

set_option autoImplicit false

namespace ConformalDimension

open HigherDimLQGMetric

/-- Provider of `strong_nonempty_two` (exact statement of the frozen anchor). -/
theorem strong_nonempty_two_impl :
    ∀ γ : ℝ, 0 < γ → γ < 2 →
      0 < LQGMetric.xiGamma γ ∧ ∃ D : DistRd 2 → ContMetric 2,
        IsStrongExpMetric 2 (LQGMetric.xiGamma γ) (((2 : ℕ) : ℝ) / γ + γ / 2) D :=
  strong_nonempty_two_proof

end ConformalDimension
