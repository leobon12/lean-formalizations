import ParameterizedWalk.Frozen.TargetPath
import ParameterizedWalk.Frozen.PathSpaceInstBorelSpace

/-!
# Frozen definition: `targetLaw`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, `µ^z`: PDF p. 5, txt l. 217; blueprint W1 Setup 1.4(g).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
open scoped ENNReal NNReal

open BouRabeeGwynne

namespace ParameterizedWalk

/-- `μ^z`: the law of `X_{t ∧ τ_U}` for the time-changed Brownian motion started at `z`. -/
noncomputable def targetLaw {d : ℕ} (U D : Set (Euc d)) (A : BrownianPath d → ℝ≥0 → ℝ≥0) (z : Euc d) :
    Measure (PathSpace d) :=
  (euclideanWienerLaw d).map (targetPath U D A z)

end ParameterizedWalk
