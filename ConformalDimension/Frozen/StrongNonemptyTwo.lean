-- FROZEN_ANCHOR_PREFIX_BEGIN
import HigherDimLQGMetric.Frozen.IsStrongExpMetric
import LQGMetric.Statement.LQGMetric
import ConformalDimension.Frozen.ConfDim
import ConformalDimension.Assembly.StrongNonemptyTwo

/-!
# Frozen theorem: `strong_nonempty_two`

Anchor of the statement surface of the conformal-dimension formalization (manifest
`ConformalDimension/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md` C1, C6, C7).
Source: `source/conformal-dimension-2026-11-23.pdf` ([CD], cited by line of the text extraction `.txt`):
[CD] l. 58–70 and Proposition 1.1 (l. 100: "In dimension two, the construction and covariance are supplied by
[8, 4]"): non-vacuity of `theorem12` for d = 2: for 0 < γ < 2 the planar Weyl parameter ξ_γ = γ/d_γ (`LQGMetric.xiGamma γ`) is
positive and there is a strong assignment on ℝ² at (ξ_γ, 2/γ + γ/2) (it will be the transport of Gwynne–Miller's metric;
this anchor asserts existence only — the identification with Gwynne–Miller's metric is `corollary14_planar`'s job; statement
audit AUD-S1, optional change O1).

State `DRAFT_SORRY`: the body is exactly `by sorry` until it is sealed as
`by exact ConformalDimension.strong_nonempty_two_impl` (provider `ConformalDimension.Assembly.StrongNonemptyTwo`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ConformalDimension

open HigherDimLQGMetric

/-- Non-vacuity of `theorem12` for `d = 2`: a strong assignment on `ℝ²` exists at `(ξ_γ, 2/γ + γ/2)`. -/
theorem strong_nonempty_two :
    ∀ γ : ℝ, 0 < γ → γ < 2 →
      0 < LQGMetric.xiGamma γ ∧ ∃ D : DistRd 2 → ContMetric 2,
        IsStrongExpMetric 2 (LQGMetric.xiGamma γ) (((2 : ℕ) : ℝ) / γ + γ / 2) D :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ConformalDimension.strong_nonempty_two_impl
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConformalDimension
-- FROZEN_ANCHOR_SUFFIX_END
