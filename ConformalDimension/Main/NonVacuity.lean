import HigherDimLQGContinuity.Frozen.Prop18
import HigherDimLQGMetric.Frozen.Theorem12
import HigherDimLQGMetric.Frozen.IsStrongExpMetric
import HigherDimLQGMetric.Frozen.DistExp
import ConformalDimension.ConfDimAPI.Parameters

/-!
# Non-vacuity of `theorem12` for `d ≥ 3` (blueprint D §3.3): provider of `strong_nonempty_ge_three`

`ConformalDimension.strong_nonempty_ge_three_proof` has exactly the statement of the frozen anchor
`ConformalDimension.strong_nonempty_ge_three` (`ConformalDimension/Frozen/StrongNonemptyGeThree.lean`; same opens,
same namespace), restated verbatim by the provider `ConformalDimension.strong_nonempty_ge_three_impl` in `ConformalDimension.Assembly.StrongNonemptyGeThree`, which seals the anchor.

*Proof* (blueprint D §3.3). `HigherDimLQGContinuity.prop18 d hd` gives `Ξ` with `Ξ 0 = 0`, `Ξ` strictly increasing on
`[0, √(2d))`, and for `γ ∈ (0, √(2d))`, `ξ > 0`: `distExp d ξ = d/γ + γ/2 ↔ ξ = Ξ γ`. Hence `Ξ γ > Ξ 0 = 0` and
`distExp d (Ξ γ) = d/γ + γ/2 > √(2d)` (Lemma 0.1, `sqrt_lt_div_add_half`), and `HigherDimLQGMetric.theorem12` gives a
strong assignment at `(Ξ γ, distExp d (Ξ γ))`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ConformalDimension

open HigherDimLQGMetric

/-- Non-vacuity of `theorem12` for `d ≥ 3`: the paper's subcritical metric exists at its parameters (provider of the
frozen anchor `strong_nonempty_ge_three`, exactly its statement). -/
theorem strong_nonempty_ge_three_proof :
    ∀ (d : ℕ) (γ : ℝ), 3 ≤ d → 0 < γ → γ < Real.sqrt (2 * d) →
      ∃ ξ : ℝ, 0 < ξ ∧ distExp d ξ = (d : ℝ) / γ + γ / 2 ∧
        ∃ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D := by
  intro d γ hd hγ hγc
  obtain ⟨-, -, -, Ξ, hΞ0, hmono, -, -, hchar, -⟩ := HigherDimLQGContinuity.prop18 d hd
  have hQ : Real.sqrt (2 * d) < (d : ℝ) / γ + γ / 2 := sqrt_lt_div_add_half (Nat.cast_nonneg d) hγ hγc
  have hpos : 0 < Ξ γ := by
    have h0 : (0 : ℝ) ∈ Ico 0 (Real.sqrt (2 * d)) := ⟨le_rfl, hγ.trans hγc⟩
    have := hmono h0 ⟨hγ.le, hγc⟩ hγ
    rwa [hΞ0] at this
  have hξQ : distExp d (Ξ γ) = (d : ℝ) / γ + γ / 2 := (hchar γ ⟨hγ, hγc⟩ (Ξ γ) hpos).2 rfl
  obtain ⟨⟨D, hD, -⟩, -⟩ := HigherDimLQGMetric.theorem12 d (Ξ γ) hd hpos (hξQ ▸ hQ)
  exact ⟨Ξ γ, hpos, hξQ, D, hξQ ▸ hD⟩

end ConformalDimension
