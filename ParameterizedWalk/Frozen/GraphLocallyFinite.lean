import BouRabeeGwynne.DualCells
import BouRabeeGwynne.DiscretePDE

/-!
# Frozen definition: `GraphLocallyFinite`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, the paper's orthogonal tiling graphs are locally finite: blueprint W1 Def 1.0.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open BouRabeeGwynne

namespace ParameterizedWalk

/-- The paper's standing requirement that the tiling graph be locally finite. -/
def GraphLocallyFinite {d : ℕ} (T : OrthogonalTiling d) : Prop := ∀ v, (T.neighbors v).Finite

end ParameterizedWalk
