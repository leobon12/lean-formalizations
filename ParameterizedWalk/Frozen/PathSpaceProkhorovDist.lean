import ParameterizedWalk.Frozen.PathSpaceInstBorelSpace

/-!
# Frozen definition: `PathSpace.prokhorovDist`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, `d^Pr`: PDF p. 5, txt l. 226 (1.16), l. 235 (1.17), Notation 9.17 of the paper; blueprint W1 Setup 1.4(h).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
open scoped ENNReal NNReal Topology

open BouRabeeGwynne

namespace ParameterizedWalk

/-- The paper's `d^Pr` between two laws on `C([0,∞), ℝ^d)`. -/
noncomputable def PathSpace.prokhorovDist {d : ℕ} (μ ν : Measure (PathSpace d)) : ℝ≥0∞ :=
  levyProkhorovEDist μ ν

end ParameterizedWalk
