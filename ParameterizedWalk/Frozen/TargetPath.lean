import ParameterizedWalk.Frozen.StoppedPath
import ParameterizedWalk.Frozen.TimeChangedPath
import ParameterizedWalk.Frozen.StartAt

/-!
# Frozen definition: `targetPath`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, `X_{t∧τ_U}` from `z`: PDF p. 5, txt l. 217; blueprint W1 Setup 1.4(g).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
open scoped ENNReal NNReal

open BouRabeeGwynne

namespace ParameterizedWalk

/-- The target path map `ω ↦ (X_{t ∧ τ_U})_t` for `X` the time change started at `z`. -/
noncomputable def targetPath {d : ℕ} (U D : Set (Euc d)) (A : BrownianPath d → ℝ≥0 → ℝ≥0) (z : Euc d)
    (ω : BrownianPath d) : PathSpace d :=
  stoppedPath U (timeChangedPath D A (startAt z ω))

end ParameterizedWalk
