import ParameterizedWalk.Frozen.IsHoldingInterval
import ParameterizedWalk.Frozen.AffinePiece

/-!
# Frozen definition: `InterpolatesOn`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, "linearly interpolates between states": PDF p. 4, txt l. 198–199; blueprint W1 Setup 1.4(d).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped NNReal

open BouRabeeGwynne

namespace ParameterizedWalk

/-- `y` agrees with the linear interpolation of `x` ("interpolates between states") on every complete
holding interval. -/
def InterpolatesOn {d : ℕ} {V : Type*} (pos : V → Euc d) (x : ℝ≥0 → Option V) (y : ℝ≥0 → Euc d) : Prop :=
  ∀ v w s t, IsHoldingInterval x v w s t → ∀ r ∈ Set.Ico s t, y r = affinePiece (pos v) (pos w) s t r

end ParameterizedWalk
