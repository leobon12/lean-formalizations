import ConformalDimension.Frozen.MetricOnSpace

/-!
# Frozen definition: `MetricOn.instMetricSpace`

Anchor of the statement surface of the conformal-dimension formalization (manifest
`ConformalDimension/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md` C1, C6).
Source: `source/conformal-dimension-2026-11-23.pdf` ([CD], cited by line of the text extraction `.txt`):
[CD] l. 52–55: `(X, δ)` as a metric space, `dist x y = δ x y` (all other `MetricSpace` fields are
Mathlib's defaults derived from `dist`, so the topology and uniformity are those of `δ`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section


namespace ConformalDimension

/-- `(X, δ)` as a metric space: `dist x y = δ x y`. -/
@[instance_reducible, instance]
def MetricOn.instMetricSpace {X : Type*} (δ : MetricOn X) : MetricSpace δ.Space where
  dist x y := δ.toFun x y
  dist_self x := δ.self_eq_zero x
  dist_comm x y := δ.symm x y
  dist_triangle x y z := δ.triangle x y z
  eq_of_dist_eq_zero {x y} h := δ.eq_of_eq_zero x y h

end ConformalDimension
