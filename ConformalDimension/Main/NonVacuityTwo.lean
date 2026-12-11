import ConformalDimension.Planar.Strong
import ConformalDimension.Frozen.ConfDim
import HigherDimLQGMetric.Frozen.IsStrongExpMetric
import LQGMetric.Assembly.MainFinal

/-!
# Non-vacuity of `theorem12` for `d = 2` (blueprint D §3.4, §7.7): provider of `strong_nonempty_two`

`ConformalDimension.strong_nonempty_two_proof` has exactly the statement of the frozen anchor
`ConformalDimension.strong_nonempty_two` (`ConformalDimension/Frozen/StrongNonemptyTwo.lean`; same opens, same namespace),
so that the provider `ConformalDimension.strong_nonempty_two_impl` (module `ConformalDimension.Assembly.StrongNonemptyTwo`)
can restate the anchor verbatim and prove it by `strong_nonempty_two_proof`.

*Proof.* For `0 < γ < 2`: `ξ_γ = γ/d_γ > 0` (`LQGMetric.GM.xiGamma_pos`); the existence half of Gwynne–Miller's
Theorem 1.2 (`LQGMetric.theorem12_proved`) gives a strong γ-LQG metric `D`; its transport `M ∘ D ∘ T⁻¹` to `ℝ²` is a
strong exponential metric at `(ξ_γ, 2/γ + γ/2)` (`ConformalDimension.Planar.isStrongExpMetric_transport`, item (b)).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ConformalDimension

open HigherDimLQGMetric

/-- Non-vacuity of `theorem12` for `d = 2`: Gwynne–Miller's metric transported to `ℝ²` is strong at
`(ξ_γ, 2/γ + γ/2)` (exactly the statement of the frozen anchor `strong_nonempty_two`). -/
theorem strong_nonempty_two_proof :
    ∀ γ : ℝ, 0 < γ → γ < 2 →
      0 < LQGMetric.xiGamma γ ∧ ∃ D : DistRd 2 → ContMetric 2,
        IsStrongExpMetric 2 (LQGMetric.xiGamma γ) (((2 : ℕ) : ℝ) / γ + γ / 2) D := by
  intro γ hγ hγ2
  obtain ⟨⟨D, hD, -⟩, -⟩ := LQGMetric.theorem12_proved γ hγ hγ2
  exact ⟨LQGMetric.GM.xiGamma_pos hγ, Planar.transport D, Planar.isStrongExpMetric_transport hD⟩

end ConformalDimension
