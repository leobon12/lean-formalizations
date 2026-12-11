import ParameterizedWalk.Frozen.RefGraph
import ParameterizedWalk.Frozen.CellMass

/-!
# Frozen definition: `refRate`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, the rate `π(v)/µ(P_v)`: PDF p. 4, txt l. 195–196; blueprint W1 Setup 1.4(b), minimal choice `m_n =
π_{H_n}/µ(P_v)`; ruling W15.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

open BouRabeeGwynne ReflectedWalk

namespace ParameterizedWalk

/-- The rate function `m(v) = π_H(v)/μ(P_v)` on the reference graph (blueprint Setup 1.4(b), minimal choice). -/
noncomputable def refRate {d : ℕ} (T : OrthogonalTiling d) (hfin : GraphLocallyFinite T)
    (U : Set (Euc d)) (μ : Measure (Euc d)) (v : closedCellsMeeting T U) : ℝ :=
  (refGraph T hfin U).pi v / cellMass T μ v

end ParameterizedWalk
