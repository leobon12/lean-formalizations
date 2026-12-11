import BouRabeeGwynne.StoppedCurveLaws
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Frozen definition: `pathExitTime`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, `τ_U = inf{t ≥ 0 : X_t ∉ U}`: PDF p. 4, txt l. 203; blueprint W1 §1.3 (the time change).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped ENNReal NNReal Topology

open BouRabeeGwynne

namespace ParameterizedWalk

/-- First exit time of a continuous path from `U`: `inf {t ≥ 0 : y t ∉ U}` (`∞` if none). This is
`BouRabeeGwynne.continuousExitTime` with start shift `0`. -/
noncomputable def pathExitTime {d : ℕ} (U : Set (Euc d)) (y : C(ℝ≥0, Euc d)) : ℝ≥0∞ :=
  continuousExitTime U 0 y

end ParameterizedWalk
