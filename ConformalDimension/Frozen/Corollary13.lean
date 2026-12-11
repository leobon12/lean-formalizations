-- FROZEN_ANCHOR_PREFIX_BEGIN
import ConformalDimension.Frozen.ConfDim
import HigherDimLQGMetric.Frozen.IsWeakExpMetric
import HigherDimLQGMetric.Frozen.DistExp
import HigherDimLQGMetric.Frozen.IsWholeSpaceLGF
import HigherDimLQGMetric.Frozen.ContMetricInstMetricSpace
import ConformalDimension.Assembly.Corollary13

/-!
# Frozen theorem: `corollary13`

Anchor of the statement surface of the conformal-dimension formalization (manifest
`ConformalDimension/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md` C1, C6, C7).
Source: `source/conformal-dimension-2026-11-23.pdf` ([CD], cited by line of the text extraction `.txt`):
[CD] Corollary 1.3 (l. 137–140) and §10 (l. 1539–1544), dimensions d ≥ 3 (ruling C7): every weak subcritical
exponential metric (the Contreras Hip–Zhuang weak class `IsWeakExpMetric`, arbitrary normalizers c; subcritical =
√(2d) < Q(ξ) = `distExp d ξ`, equivalently 0 < γ < √(2d) with Q(ξ) = d/γ + γ/2) has a.s. Cdim(ℝ^d, D_h) = d.

State `DRAFT_SORRY`: the body is exactly `by sorry` until it is sealed as
`by exact ConformalDimension.corollary13_impl` (provider `ConformalDimension.Assembly.Corollary13`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ConformalDimension

open HigherDimLQGMetric

/-- **Corollary 1.3**, `d ≥ 3`: every weak subcritical exponential metric has conformal dimension `d` almost surely. -/
theorem corollary13 :
    ∀ (d : ℕ) (ξ : ℝ), 3 ≤ d → 0 < ξ → Real.sqrt (2 * d) < distExp d ξ →
    ∀ (D : DistRd d → ContMetric d) (c : ℝ → ℝ), IsWeakExpMetric d ξ D c →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∀ᵐ ω ∂P, confDim (D (h ω)).Space = d :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ConformalDimension.corollary13_impl
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConformalDimension
-- FROZEN_ANCHOR_SUFFIX_END
