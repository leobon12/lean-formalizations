import ParameterizedWalk.Frozen.IsParamWalk
import ParameterizedWalk.Frozen.InterpolatesOn

/-!
# Frozen definition: `IsInterpolatedWalkVersion`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, the modification of `X^n` at the `∞`-times: PDF p. 4, txt l. 199–201; blueprint W1 Setup 1.4(f) (Prop 3.14,
3.15 of W2); ruling W16.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
open scoped ENNReal NNReal

open BouRabeeGwynne ReflectedWalk

namespace ParameterizedWalk

/-- A continuous version of the interpolated parameterized walk started at `v₀`: a walk family `𝓧` on the
reference graph and a continuous path `Y ω` that almost surely agrees with the interpolation of `𝓧` on every
holding interval (the modification of `X^n` at the `∞`-times, Proposition 3.14). -/
structure IsInterpolatedWalkVersion {d : ℕ} (T : OrthogonalTiling d) (hfin : GraphLocallyFinite T)
    (U : Set (Euc d)) (μ : Measure (Euc d)) (v₀ : closedCellsMeeting T U)
    (𝓧 : ProcessFamily (closedCellsMeeting T U)) (Y : 𝓧.Ω → C(ℝ≥0, Euc d)) : Prop where
  walk : IsParamWalk T hfin U μ 𝓧
  interpolates : ∀ᵐ ω ∂𝓧.P v₀, InterpolatesOn (fun v : closedCellsMeeting T U => T.pos v) (𝓧.trajectory ω) (Y ω)

end ParameterizedWalk
