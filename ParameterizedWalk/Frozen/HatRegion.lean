import ParameterizedWalk.Frozen.StarRegion
import ParameterizedWalk.Frozen.CellsMeeting

/-!
# Frozen definition: `hatRegion`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, (1.8): PDF p. 3, txt l. 110; blueprint W1 (1.8). Not used by the statements (proof-side notion).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open BouRabeeGwynne

namespace ParameterizedWalk

/-- (1.8) `Û = Q_{V[U]}`. -/
def hatRegion {d : ℕ} (T : OrthogonalTiling d) (U : Set (Euc d)) : Set (Euc d) :=
  starRegion T (cellsMeeting T U)

end ParameterizedWalk
