import BouRabeeGwynne.DualCells
import BouRabeeGwynne.DiscretePDE

/-!
# Frozen definition: `cellsMeeting`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, (1.6): PDF p. 3, txt l. 102; blueprint W1 (1.6) and the paragraph after (1.8) (paper's footnote 1).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open BouRabeeGwynne

namespace ParameterizedWalk

/-- (1.6) `V[U] = {v : P_v ∩ U ≠ ∅}` (the paper's footnote 1: BRG's `interiorVertices U = V ∩ U` is the
paper's `Ṽ[U]`). -/
def cellsMeeting {d : ℕ} (T : OrthogonalTiling d) (U : Set (Euc d)) : Set T.V :=
  {v | ((T.cell v).carrier ∩ U).Nonempty}

end ParameterizedWalk
