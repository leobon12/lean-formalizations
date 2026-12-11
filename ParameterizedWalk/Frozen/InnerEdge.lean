import BouRabeeGwynne.DualCells
import BouRabeeGwynne.DiscretePDE

/-!
# Frozen definition: `innerEdge`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, (1.3): PDF p. 2, txt l. 91; blueprint W1 (1.3). Not used by the statements (proof-side notion).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open BouRabeeGwynne

namespace ParameterizedWalk

/-- (1.3) `E[A]`: edges with both endpoints in `A`, as ordered adjacent pairs. -/
def innerEdge {d : ℕ} (T : OrthogonalTiling d) (A : Set T.V) (v w : T.V) : Prop :=
  T.adj v w ∧ v ∈ A ∧ w ∈ A

end ParameterizedWalk
