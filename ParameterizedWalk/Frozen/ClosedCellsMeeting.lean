import ParameterizedWalk.Frozen.CellsMeeting

/-!
# Frozen definition: `closedCellsMeeting`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, (1.5), (1.6): PDF p. 2–3, txt l. 96, 102; blueprint W1 (1.5), (1.6).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open BouRabeeGwynne

namespace ParameterizedWalk

/-- (1.6) `\overline{V[U]} = B₁ V[U]`. -/
def closedCellsMeeting {d : ℕ} (T : OrthogonalTiling d) (U : Set (Euc d)) : Set T.V :=
  T.closedVertexSet (cellsMeeting T U)

end ParameterizedWalk
