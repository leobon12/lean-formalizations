-- FROZEN_ANCHOR_PREFIX_BEGIN
import ConformalDimension.Frozen.ConfDim
import HigherDimLQGMetric.Frozen.IsStrongExpMetric
import HigherDimLQGMetric.Frozen.IsWholeSpaceLGF
import HigherDimLQGMetric.Frozen.ContMetricInstMetricSpace
import ConformalDimension.Assembly.Theorem12

/-!
# Frozen theorem: `theorem12`

Anchor of the statement surface of the conformal-dimension formalization (manifest
`ConformalDimension/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md` C1, C6, C7).
Source: `source/conformal-dimension-2026-11-23.pdf` ([CD], cited by line of the text extraction `.txt`):
[CD] Theorem 1.2 (l. 125–134) with the parameter convention (1.2) (l. 58–70), restricted to 0 < γ < √(2d)
(ruling C1): for every d ≥ 2 and every strong exponential metric at (ξ, Q), Q = d/γ + γ/2, and every whole-space
log-correlated field h (modulo constants), a.s. Cdim(ℝ^d, D_h) = d; and for each fixed p > d, a.s. there is a metric δ_p on
ℝ^d with the identity from D_h to δ_p (globally) quasisymmetric and H^p_{δ_p}(ℝ^d) = 0. Every ξ > 0 is allowed (no
hypothesis Q_d(ξ) = Q; ruling C6); the hypotheses are satisfiable at the paper's parameters: `strong_nonempty_ge_three`
(d ≥ 3, with Q_d(ξ) = d/γ + γ/2) and `strong_nonempty_two` (d = 2, existence of a strong assignment at (ξ_γ, 2/γ + γ/2));
statement audit AUD-S1, note O3. No common exceptional event over the parameters, no attainment of the infimum, no
quasisymmetry to the Euclidean metric is asserted (l. 133–135).

State `DRAFT_SORRY`: the body is exactly `by sorry` until it is sealed as
`by exact ConformalDimension.theorem12_impl` (provider `ConformalDimension.Assembly.Theorem12`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ConformalDimension

open HigherDimLQGMetric

/-- **Theorem 1.2** (subcritical case, every `d ≥ 2`): almost surely `Cdim(ℝ^d, D_h) = d`; more precisely, for each fixed
`p > d`, almost surely some metric `δ_p` on `ℝ^d` makes the identity `(ℝ^d, D_h) → (ℝ^d, δ_p)` quasisymmetric and has
`H^p_{δ_p}(ℝ^d) = 0`. -/
theorem theorem12 :
    ∀ (d : ℕ) (γ ξ : ℝ), 2 ≤ d → 0 < γ → γ < Real.sqrt (2 * d) → 0 < ξ →
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      (∀ᵐ ω ∂P, confDim (D (h ω)).Space = d) ∧
      ∀ p : ℝ, (d : ℝ) < p → ∀ᵐ ω ∂P, ∃ δ : MetricOn (D (h ω)).Space,
        IsQuasisymmetric δ.pt ∧ μH[p] (univ : Set δ.Space) = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ConformalDimension.theorem12_impl
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConformalDimension
-- FROZEN_ANCHOR_SUFFIX_END
