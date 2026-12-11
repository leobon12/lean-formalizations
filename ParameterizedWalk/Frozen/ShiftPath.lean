import BouRabeeGwynne.EuclideanWienerLaw

/-!
# Frozen definition: `shiftPath`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, the shift `θ`: blueprint W5 Convention 9.0(a).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped NNReal

open BouRabeeGwynne

namespace ParameterizedWalk

/-- The shift `θ_s f = f(s + ·)`. -/
def shiftPath {d : ℕ} (s : ℝ≥0) (f : BrownianPath d) : BrownianPath d :=
  f.comp ⟨fun t => s + t, by fun_prop⟩

end ParameterizedWalk
