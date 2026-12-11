import ParameterizedWalk.Frozen.CellsMeeting
import ParameterizedWalk.Frozen.BoundaryCellsMeeting
import ParameterizedWalk.Frozen.CellMass
import ParameterizedWalk.Frozen.DiscreteLaplacian

/-!
# Frozen definition: `SolvesDiscretePDE`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, (1.19): PDF p. 6, txt l. 291; blueprint W1 (1.19).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

open BouRabeeGwynne

namespace ParameterizedWalk

/-- (1.19): `-Δ u(v) + μ(P_v) u(v) = ν(P_v)` on `V[U]`, `u = u_C` on `∂V[U]`. -/
def SolvesDiscretePDE {d : ℕ} (T : OrthogonalTiling d) (U : Set (Euc d)) (μ ν₁ ν₂ : Measure (Euc d))
    (uC : Euc d → ℝ) (u : T.V → ℝ) : Prop :=
  (∀ v ∈ cellsMeeting T U,
      -discreteLaplacian T u v + cellMass T μ v * u v = cellMass T ν₁ v - cellMass T ν₂ v) ∧
    ∀ v ∈ boundaryCellsMeeting T U, u v = uC (T.pos v)

end ParameterizedWalk
