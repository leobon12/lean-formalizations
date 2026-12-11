import BouRabeeGwynne.DualCells
import BouRabeeGwynne.DiscretePDE

/-!
# Frozen definition: `cellMass`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, `µ(P_v)`: PDF p. 4, 6, txt l. 196, (1.19); blueprint W1 Setup 1.4(b), (1.19) (R2-W1#14: `µ` lives on `D`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

open BouRabeeGwynne

namespace ParameterizedWalk

/-- The cell mass `μ(P_v)` as a real number. -/
noncomputable def cellMass {d : ℕ} (T : OrthogonalTiling d) (μ : Measure (Euc d)) (v : T.V) : ℝ :=
  (μ (T.cell v).carrier).toReal

end ParameterizedWalk
