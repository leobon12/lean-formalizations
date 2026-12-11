import ParameterizedWalk.Frozen.ClosedCellsMeeting
import ParameterizedWalk.Frozen.PathSpace
import ParameterizedWalk.Frozen.StopAt
import ParameterizedWalk.Frozen.InterpolatedExitTime
import ReflectedWalk.Theorem16Statement

/-!
# Frozen definition: `walkPath`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, `X^n_{t∧τ^n_U}`: PDF p. 5, txt l. 214–217; blueprint W1 Setup 1.4(e),(f).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped NNReal

open BouRabeeGwynne ReflectedWalk

namespace ParameterizedWalk

/-- The path `t ↦ Ŷ_{t ∧ τ^n_U}`: the continuous version stopped at the exit time of the unmodified walk. -/
noncomputable def walkPath {d : ℕ} {T : OrthogonalTiling d} (U : Set (Euc d))
    (𝓧 : ProcessFamily (closedCellsMeeting T U)) (Y : 𝓧.Ω → C(ℝ≥0, Euc d)) (ω : 𝓧.Ω) : PathSpace d :=
  ⟨stopAt (Y ω) (interpolatedExitTime (fun v : closedCellsMeeting T U => T.pos v) U (𝓧.trajectory ω))⟩

end ParameterizedWalk
