import ConformalDimension.Frozen.MetricOn

/-!
# Frozen definition: `MetricOn.Space`

Anchor of the statement surface of the conformal-dimension formalization (manifest
`ConformalDimension/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md` C1, C6).
Source: `source/conformal-dimension-2026-11-23.pdf` ([CD], cited by line of the text extraction `.txt`):
[CD] l. 52–55: the set `X` carrying the metric `δ`, a type synonym (pattern of
`HigherDimLQGMetric.ContMetric.Space`), so that `dimH` and `μH[p]` read `δ` from an instance.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section


namespace ConformalDimension

/-- `X` carrying the metric `δ` (a type synonym). -/
def MetricOn.Space {X : Type*} (_δ : MetricOn X) : Type _ := X

end ConformalDimension
