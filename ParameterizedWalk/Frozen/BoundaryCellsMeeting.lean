import ParameterizedWalk.Frozen.CellsMeeting

/-!
# Frozen definition: `boundaryCellsMeeting`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, (1.5), (1.6): PDF p. 2–3, txt l. 96, 102; blueprint W1 (1.5), (1.6).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open BouRabeeGwynne

namespace ParameterizedWalk

/-- (1.5)–(1.6) `∂V[U] = B₁ V[U] \ V[U]`. -/
def boundaryCellsMeeting {d : ℕ} (T : OrthogonalTiling d) (U : Set (Euc d)) : Set T.V :=
  T.vertexBoundary (cellsMeeting T U)

end ParameterizedWalk
