import BouRabeeGwynne.EuclideanWienerLaw

/-!
# Frozen definition: `speedTwo`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, ruling W8; blueprint W1 §1.3 (normalization, W1#01), W5 Convention 9.0(a): `B_t = W_{2t}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped NNReal

open BouRabeeGwynne

namespace ParameterizedWalk

/-- Time scaling by `2`: `t ↦ ω (2 t)`. -/
def speedTwo {d : ℕ} (ω : BrownianPath d) : BrownianPath d := ω.comp ⟨fun t => 2 * t, by fun_prop⟩

end ParameterizedWalk
