import ParameterizedWalk.Frozen.StarCell

/-!
# Frozen definition: `starRegion`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, (1.4): PDF p. 2, txt l. 93; blueprint W1 (1.4).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open BouRabeeGwynne

namespace ParameterizedWalk

/-- (1.4) `Q_A = ⋃_{v ∈ A} Q_v`. -/
def starRegion {d : ℕ} (T : OrthogonalTiling d) (A : Set T.V) : Set (Euc d) := ⋃ v ∈ A, starCell T v

end ParameterizedWalk
