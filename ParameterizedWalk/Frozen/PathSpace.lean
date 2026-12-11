import BouRabeeGwynne.StoppedCurveLaws
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Frozen definition: `PathSpace`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, the path space `C([0,∞), ℝ^d)` of the laws `µ^{n,z}`, `µ^z`: PDF p. 5, txt l. 219; blueprint W1 Setup 1.4(h).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped ENNReal NNReal Topology

open BouRabeeGwynne

namespace ParameterizedWalk

/-- `C([0,∞), ℝ^d)`, wrapped so that it can carry the local-uniform metric `ρ` (no clash with the
compact-open topology instance of `C(ℝ≥0, Euc d)`). -/
@[ext] structure PathSpace (d : ℕ) where
  /-- The underlying continuous path. -/
  path : C(ℝ≥0, Euc d)

end ParameterizedWalk
