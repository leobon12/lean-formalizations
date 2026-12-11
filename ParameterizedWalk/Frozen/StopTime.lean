import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Frozen definition: `stopTime`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, `t ∧ τ` in (1.18): PDF p. 5, txt l. 247; blueprint W1 Thm 1.10.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped ENNReal NNReal

namespace ParameterizedWalk

/-- `min t τ` for `τ ∈ [0,∞]`, as a time. -/
noncomputable def stopTime (t : ℝ≥0) (τ : ℝ≥0∞) : ℝ≥0 := if τ = ⊤ then t else min t τ.toNNReal

end ParameterizedWalk
