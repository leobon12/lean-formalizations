import ParameterizedWalk.Frozen.ToConductanceGraph
import ParameterizedWalk.Frozen.CellMass

/-!
# Frozen definition: `paramRate`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, the paper's rate `π(v)/µ(P_v)` on `G_n`: PDF p. 4, txt l. 195–196; blueprint W1 Setup 1.4(b). Not used by the
statements (ruling W15: optional `G_n` corollary).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

open BouRabeeGwynne

namespace ParameterizedWalk

/-- The paper's rate function `m(v) = π(v) / μ(P_v)` (§1.4). -/
noncomputable def paramRate {d : ℕ} (T : OrthogonalTiling d) (hfin : GraphLocallyFinite T)
    (μ : Measure (Euc d)) (v : T.V) : ℝ :=
  (toConductanceGraph T hfin).pi v / cellMass T μ v

end ParameterizedWalk
