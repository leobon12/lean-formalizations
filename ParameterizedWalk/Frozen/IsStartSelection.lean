import ParameterizedWalk.Frozen.ClosedCellsMeeting

/-!
# Frozen definition: `IsStartSelection`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, `z^n` the closest point: PDF p. 4, txt l. 194; blueprint W1 Setup 1.4(a) (W1#05); ruling W18.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter

open BouRabeeGwynne

namespace ParameterizedWalk

/-- Starting vertices `z^n` (paper: "the closest point in `\overline{V_n[U]}` to `z`"; blueprint Setup 1.4(a):
any near-closest vertex). Ruling W18: any selection in `\overline{V_n[U]}` whose distance to `z` tends to
`0` uniformly on `U`; it contains the blueprint's choices (`‖z^n - z‖ ≤ 2ε_n`) and every closest point. -/
def IsStartSelection {d : ℕ} (G : ℕ → OrthogonalTiling d) (U : Set (Euc d))
    (s : (n : ℕ) → Euc d → closedCellsMeeting (G n) U) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z ∈ U, dist ((G n).pos (s n z)) z ≤ ε

end ParameterizedWalk
