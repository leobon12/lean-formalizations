-- FROZEN_ANCHOR_PREFIX_BEGIN
import HigherDimLQGMetric.Frozen.IsStrongExpMetric
import HigherDimLQGMetric.Frozen.DistExp
import ConformalDimension.Frozen.ConfDim
import ConformalDimension.Assembly.StrongNonemptyGeThree

/-!
# Frozen theorem: `strong_nonempty_ge_three`

Anchor of the statement surface of the conformal-dimension formalization (manifest
`ConformalDimension/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md` C1, C6, C7).
Source: `source/conformal-dimension-2026-11-23.pdf` ([CD], cited by line of the text extraction `.txt`):
[CD] l. 58–70 and Proposition 1.1 (l. 80–107; for d ≥ 3 the subcritical strong assignment of [9]): non-vacuity of
`theorem12` for d ≥ 3: for every 0 < γ < √(2d) there are ξ > 0 with Q_d(ξ) = `distExp d ξ` = d/γ + γ/2 (the paper's
parameter convention) and a strong assignment at (ξ, d/γ + γ/2).

State `DRAFT_SORRY`: the body is exactly `by sorry` until it is sealed as
`by exact ConformalDimension.strong_nonempty_ge_three_impl` (provider `ConformalDimension.Assembly.StrongNonemptyGeThree`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ConformalDimension

open HigherDimLQGMetric

/-- Non-vacuity of `theorem12` for `d ≥ 3`: the paper's subcritical metric exists at its parameters. -/
theorem strong_nonempty_ge_three :
    ∀ (d : ℕ) (γ : ℝ), 3 ≤ d → 0 < γ → γ < Real.sqrt (2 * d) →
      ∃ ξ : ℝ, 0 < ξ ∧ distExp d ξ = (d : ℝ) / γ + γ / 2 ∧
        ∃ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ConformalDimension.strong_nonempty_ge_three_impl
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConformalDimension
-- FROZEN_ANCHOR_SUFFIX_END
