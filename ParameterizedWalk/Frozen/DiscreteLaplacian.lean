import BouRabeeGwynne.DiscretePDE

/-!
# Frozen definition: `discreteLaplacian`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, (1.13): PDF p. 3, txt l. 154; blueprint W1 (1.13).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open BouRabeeGwynne

namespace ParameterizedWalk

/-- The discrete Laplacian (1.13) `Δ_a u(v) = ∑_{w ∼ v} a(v,w)(u(w) - u(v))` (finite sum for locally finite
graphs; BRG's `conductanceReal` vanishes off edges). -/
noncomputable def discreteLaplacian {d : ℕ} (T : OrthogonalTiling d) (u : T.V → ℝ) (v : T.V) : ℝ :=
  ∑' w, T.conductanceReal v w * (u w - u v)

end ParameterizedWalk
