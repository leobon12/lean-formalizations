import ParameterizedWalk.Frozen.PathSpaceInstPseudoEMetricSpace

/-!
# Frozen definition: `PathSpace.instMeasurableSpace`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, blueprint W1 Setup 1.4(h): Borel σ-algebra of `ρ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped ENNReal NNReal Topology

open BouRabeeGwynne

namespace ParameterizedWalk

/-- Borel σ-algebra of the local-uniform metric. -/
noncomputable instance PathSpace.instMeasurableSpace {d : ℕ} : MeasurableSpace (PathSpace d) :=
  borel (PathSpace d)

end ParameterizedWalk
