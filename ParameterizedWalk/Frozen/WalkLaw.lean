import ParameterizedWalk.Frozen.WalkPath
import ParameterizedWalk.Frozen.PathSpaceInstBorelSpace

/-!
# Frozen definition: `walkLaw`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, `µ^{n,z}`: PDF p. 5, txt l. 214–217; blueprint W1 Setup 1.4(f).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
open scoped NNReal

open BouRabeeGwynne ReflectedWalk

namespace ParameterizedWalk

/-- `μ^{n,z}`: the law of `walkPath` under the walk started at `v₀ = z^n`. -/
noncomputable def walkLaw {d : ℕ} {T : OrthogonalTiling d} (U : Set (Euc d)) (v₀ : closedCellsMeeting T U)
    (𝓧 : ProcessFamily (closedCellsMeeting T U)) (Y : 𝓧.Ω → C(ℝ≥0, Euc d)) : Measure (PathSpace d) :=
  (𝓧.P v₀).map (walkPath U 𝓧 Y)

end ParameterizedWalk
