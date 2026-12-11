import ParameterizedWalk.Frozen.StarRegion

/-!
# Frozen definition: `tildeRegion`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, (1.6), (1.8): PDF p. 3, txt l. 102, 110; blueprint W1 (1.8) (W1#09).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open BouRabeeGwynne

namespace ParameterizedWalk

/-- (1.8) `Ũ = Q_{Ṽ[U]}` with `Ṽ[U] = V ∩ U` (BRG `interiorVertices`). -/
def tildeRegion {d : ℕ} (T : OrthogonalTiling d) (U : Set (Euc d)) : Set (Euc d) :=
  starRegion T (T.interiorVertices U)

end ParameterizedWalk
