import ParameterizedWalk.Frozen.PathSpace
import ParameterizedWalk.Frozen.StopAt
import ParameterizedWalk.Frozen.PathExitTime

/-!
# Frozen definition: `stoppedPath`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, `X_{t∧τ_U}`: PDF p. 5, txt l. 217; blueprint W1 Setup 1.4(g).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped ENNReal NNReal Topology

open BouRabeeGwynne

namespace ParameterizedWalk

/-- `t ↦ y (t ∧ τ_U(y))`, the path stopped at its first exit from `U`. -/
noncomputable def stoppedPath {d : ℕ} (U : Set (Euc d)) (y : C(ℝ≥0, Euc d)) : PathSpace d :=
  ⟨stopAt y (pathExitTime U y)⟩

end ParameterizedWalk
