import ParameterizedWalk.Frozen.PathSpaceInstMeasurableSpace

/-!
# Frozen definition: `PathSpace.instBorelSpace`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, blueprint W1 Setup 1.4(h): Borel σ-algebra of `ρ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped ENNReal NNReal Topology

open BouRabeeGwynne

namespace ParameterizedWalk

/-- The σ-algebra of `PathSpace d` is the Borel σ-algebra of `ρ`. -/
instance PathSpace.instBorelSpace {d : ℕ} : BorelSpace (PathSpace d) := ⟨rfl⟩

end ParameterizedWalk
