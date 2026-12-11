import BouRabeeGwynne.DualCells
import BouRabeeGwynne.DiscretePDE

/-!
# Frozen definition: `touchingEdge`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, (1.3): PDF p. 2, txt l. 91; blueprint W1 (1.3).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open BouRabeeGwynne

namespace ParameterizedWalk

/-- (1.3) `\overline{E[A]}`: edges with at least one endpoint in `A`, as ordered adjacent pairs. -/
def touchingEdge {d : ℕ} (T : OrthogonalTiling d) (A : Set T.V) (v w : T.V) : Prop :=
  T.adj v w ∧ (v ∈ A ∨ w ∈ A)

end ParameterizedWalk
