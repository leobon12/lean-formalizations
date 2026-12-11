import Mathlib.Topology.MetricSpace.Basic

/-!
# Frozen definition: `MetricOn`

Anchor of the statement surface of the conformal-dimension formalization (manifest
`ConformalDimension/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md` C1, C6).
Source: `source/conformal-dimension-2026-11-23.pdf` ([CD], cited by line of the text extraction `.txt`):
[CD] l. 52–55 ("id : (X, D) → (X, δ)", "metrics δ on X"): a finite metric on the set `X`, written as a function
(the four metric axioms, as in `HigherDimLQGMetric.IsMetricFn`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section


namespace ConformalDimension

/-- A (finite) metric on the set `X`, written as a function ([CD] §1: the metrics `δ` on `X` in (1.1)). -/
structure MetricOn (X : Type*) where
  /-- the distance function -/
  toFun : X → X → ℝ
  self_eq_zero : ∀ x, toFun x x = 0
  eq_of_eq_zero : ∀ x y, toFun x y = 0 → x = y
  symm : ∀ x y, toFun x y = toFun y x
  triangle : ∀ x y z, toFun x z ≤ toFun x y + toFun y z

end ConformalDimension
