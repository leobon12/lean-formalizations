import BouRabeeGwynne.DualCells
import BouRabeeGwynne.DiscretePDE

/-!
# Frozen definition: `starCell`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, (1.1), (1.2): PDF p. 2, txt l. 82, 86; blueprint W1 (1.1), (1.2).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open BouRabeeGwynne

namespace ParameterizedWalk

/-- (1.2) `Q_v = P_v ∪ ⋃_{w ∼ v} Q_{v,w}`, with `Q_{v,w}` = BRG's `dualPolytope` (1.1). -/
def starCell {d : ℕ} (T : OrthogonalTiling d) (v : T.V) : Set (Euc d) :=
  (T.cell v).carrier ∪ ⋃ w ∈ T.neighbors v, T.toTilingData.dualPolytope v w

end ParameterizedWalk
