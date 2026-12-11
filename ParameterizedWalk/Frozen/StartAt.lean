import ParameterizedWalk.Frozen.SpeedTwo

/-!
# Frozen definition: `startAt`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, ruling W8; blueprint W5 Convention 9.0(a): `B` from `x`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped NNReal

open BouRabeeGwynne

namespace ParameterizedWalk

/-- The absolute path of the speed-2 Brownian motion `B` started at `x`: `t ↦ x + ω(2t)` (ruling W8). -/
def startAt {d : ℕ} (x : Euc d) (ω : BrownianPath d) : BrownianPath d :=
  ContinuousMap.const ℝ≥0 x + speedTwo ω

end ParameterizedWalk
