import ParameterizedWalk.Frozen.RefRate
import ReflectedWalk.Theorem16Statement

/-!
# Frozen definition: `IsParamWalk`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, `X̃^n`: PDF p. 4, txt l. 194–198; blueprint W1 Setup 1.4(c); rulings W15; [GS25] Thm 1.6 (i)–(vi)
(`ReflectedWalk.IsReflectedWalk`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

open BouRabeeGwynne ReflectedWalk

namespace ParameterizedWalk

/-- `X̃` is a parameterized walk reflected off of `∞` on the reference graph with rate `π_H/μ(P_v)`: a
Gwynne–Sung reflected walk. The energy-minimiser bundle of property (vi) is existentially quantified; on a
connected graph all bundles agree on nonempty finite sets (`ConductanceGraph.energyMin_unique`). -/
def IsParamWalk {d : ℕ} (T : OrthogonalTiling d) (hfin : GraphLocallyFinite T) (U : Set (Euc d))
    (μ : Measure (Euc d)) (𝓧 : ProcessFamily (closedCellsMeeting T U)) : Prop :=
  ∃ hmin : (refGraph T hfin U).EnergyMinimizer,
    IsReflectedWalk (refGraph T hfin U) (refRate T hfin U μ) hmin 𝓧

end ParameterizedWalk
