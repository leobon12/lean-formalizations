import ParameterizedWalk.Frozen.ZeroPerimeterAtInfinity

/-!
# Frozen definition: `CoversWithZeroPerimeter`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, Definition 1.1: PDF p. 3, txt l. 114–130; blueprint W1 Def 1.1.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open BouRabeeGwynne

namespace ParameterizedWalk

/-- Definition 1.1: `T` covers `U` with zero perimeter at `∞`. -/
def CoversWithZeroPerimeter {d : ℕ} (T : OrthogonalTiling d) (U : Set (Euc d)) : Prop :=
  U \ singularSet T ⊆ ⋃ v, (T.cell v).carrier ∧ ZeroPerimeterAtInfinity T

end ParameterizedWalk
