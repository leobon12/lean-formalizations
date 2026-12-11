import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Frozen definition: `IsHoldingInterval`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, the sojourn intervals `[τ_η, τ_{η̂})`: blueprint W1 Setup 1.4(c),(d).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped NNReal

namespace ParameterizedWalk

/-- `[s, t)` is a complete holding interval of the trajectory `x` at `v` that ends with a jump to `w`:
the path is at `v` on `[s,t)`, at `w ≠ v` at time `t`, and `s` is the left end of the sojourn. -/
def IsHoldingInterval {V : Type*} (x : ℝ≥0 → Option V) (v w : V) (s t : ℝ≥0) : Prop :=
  s < t ∧ (∀ r ∈ Set.Ico s t, x r = some v) ∧ x t = some w ∧ w ≠ v ∧
    (s = 0 ∨ ∀ s' < s, ∃ q ∈ Set.Ioo s' s, x q ≠ some v)

end ParameterizedWalk
