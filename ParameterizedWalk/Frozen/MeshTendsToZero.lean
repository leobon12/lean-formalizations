import BouRabeeGwynne.DualCells
import BouRabeeGwynne.DiscretePDE

/-!
# Frozen definition: `MeshTendsToZero`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, `lim sup_v diam(P_v) = 0`: PDF p. 4, txt l. 193; blueprint W1 Setup 1.4.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter
open scoped Topology

open BouRabeeGwynne

namespace ParameterizedWalk

/-- Mesh `ε_n = sup_v diam(P_v)` tends to zero. -/
def MeshTendsToZero {d : ℕ} (G : ℕ → OrthogonalTiling d) : Prop :=
  Tendsto (fun n => (G n).mesh) atTop (𝓝 0)

end ParameterizedWalk
