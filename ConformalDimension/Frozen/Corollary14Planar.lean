-- FROZEN_ANCHOR_PREFIX_BEGIN
import ConformalDimension.Frozen.ConfDim
import LQGMetric.Statement.LQGMetric
import ConformalDimension.Assembly.Corollary14Planar

/-!
# Frozen theorem: `corollary14_planar`

Anchor of the statement surface of the conformal-dimension formalization (manifest
`ConformalDimension/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md` C1, C6, C7).
Source: `source/conformal-dimension-2026-11-23.pdf` ([CD], cited by line of the text extraction `.txt`):
[CD] Corollary 1.4, first sentence (l. 142–143), restricted to 0 < γ < 2 (ruling C1): for the canonical planar
γ-LQG metric (every strong γ-LQG metric of Gwynne–Miller, `LQGMetric.IsStrongLQGMetric`; unique up to a deterministic
constant, which does not change Cdim), a.s. Cdim(ℂ, D_h) = 2 for the whole-plane GFF h. The sphere sentence (l. 143–144)
is deferred (ruling C8).

State `DRAFT_SORRY`: the body is exactly `by sorry` until it is sealed as
`by exact ConformalDimension.corollary14_planar_impl` (provider `ConformalDimension.Assembly.Corollary14Planar`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ConformalDimension


/-- **Corollary 1.4** (planar part, `0 < γ < 2`): the γ-LQG metric has conformal dimension `2` almost surely. -/
theorem corollary14_planar :
    ∀ γ : ℝ, 0 < γ → γ < 2 →
    ∀ D : LQGMetric.DistC → LQGMetric.ContMetric, LQGMetric.IsStrongLQGMetric γ D →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → LQGMetric.DistC), LQGMetric.IsWholePlaneGFF h P →
      ∀ᵐ ω ∂P, confDim (D (h ω)).Space = 2 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ConformalDimension.corollary14_planar_impl
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConformalDimension
-- FROZEN_ANCHOR_SUFFIX_END
