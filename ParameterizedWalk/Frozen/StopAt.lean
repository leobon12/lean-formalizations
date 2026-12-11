import BouRabeeGwynne.StoppedCurveLaws
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Frozen definition: `stopAt`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, the stopped paths `X_{t∧τ}`: PDF p. 5, txt l. 214–217; blueprint W1 Setup 1.4(f),(g).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped ENNReal NNReal Topology

open BouRabeeGwynne

namespace ParameterizedWalk

/-- A continuous path stopped at the time `τ ∈ [0,∞]` (no stopping when `τ = ∞`). -/
noncomputable def stopAt {d : ℕ} (y : C(ℝ≥0, Euc d)) (τ : ℝ≥0∞) : C(ℝ≥0, Euc d) :=
  if τ = ∞ then y else y.comp ⟨fun t => min t τ.toNNReal, by fun_prop⟩

end ParameterizedWalk
