import ConformalDimension.Frozen.MetricOnInstMetricSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Frozen definition: `MetricOn.instMeasurableSpace`

Anchor of the statement surface of the conformal-dimension formalization (manifest
`ConformalDimension/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md` C1, C6).
Source: `source/conformal-dimension-2026-11-23.pdf` ([CD], cited by line of the text extraction `.txt`):
[CD] l. 130–131 (`H^p_{δ_p}`): the Borel σ-algebra of `(X, δ)`, on which Mathlib's Hausdorff measure `μH[p]`
lives.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section


namespace ConformalDimension

/-- The Borel σ-algebra of `(X, δ)`. -/
@[instance_reducible, instance]
def MetricOn.instMeasurableSpace {X : Type*} (δ : MetricOn X) : MeasurableSpace δ.Space :=
  borel δ.Space

end ConformalDimension
