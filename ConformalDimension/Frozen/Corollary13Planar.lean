-- FROZEN_ANCHOR_PREFIX_BEGIN
import ConformalDimension.Frozen.ConfDim
import LQGMetric.Statement.LQGMetric
import ConformalDimension.Assembly.Corollary13Planar

/-!
# Frozen theorem: `corollary13_planar`

Anchor of the statement surface of the conformal-dimension formalization (manifest
`ConformalDimension/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md` C1, C6, C7).
Source: `source/conformal-dimension-2026-11-23.pdf` ([CD], cited by line of the text extraction `.txt`):
[CD] Corollary 1.3 (l. 137–140), dimension d = 2 (ruling C7): every weak γ-LQG metric (the weak class of
Dubédat–Falconet–Gwynne–Pfeffer–Sun / Gwynne–Miller, `LQGMetric.IsWeakLQGMetric`), 0 < γ < 2, has a.s.
Cdim(ℂ, D_h) = 2 for the whole-plane GFF h.

State `DRAFT_SORRY`: the body is exactly `by sorry` until it is sealed as
`by exact ConformalDimension.corollary13_planar_impl` (provider `ConformalDimension.Assembly.Corollary13Planar`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ConformalDimension


/-- **Corollary 1.3**, `d = 2`: every weak γ-LQG metric, `0 < γ < 2`, has conformal dimension `2` almost surely. -/
theorem corollary13_planar :
    ∀ γ : ℝ, 0 < γ → γ < 2 →
    ∀ (D : LQGMetric.DistC → LQGMetric.ContMetric) (c : ℝ → ℝ), LQGMetric.IsWeakLQGMetric γ D c →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → LQGMetric.DistC), LQGMetric.IsWholePlaneGFF h P →
      ∀ᵐ ω ∂P, confDim (D (h ω)).Space = 2 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ConformalDimension.corollary13_planar_impl
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConformalDimension
-- FROZEN_ANCHOR_SUFFIX_END
