import ParameterizedWalk.Frozen.BoundaryCellsMeeting
import ParameterizedWalk.Frozen.DiscreteEnergy

/-!
# Frozen definition: `IsDiscreteEnergyMinimizer`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, (1.21): PDF p. 6, txt l. 310; blueprint W1 (1.21), Lemma 1.5.A.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

open BouRabeeGwynne

namespace ParameterizedWalk

/-- (1.21): `u` minimises the energy among all `f` with `f = u_C` on `∂V[U]`, and has finite energy. -/
def IsDiscreteEnergyMinimizer {d : ℕ} (T : OrthogonalTiling d) (U : Set (Euc d)) (μ : Measure (Euc d))
    (uC : Euc d → ℝ) (u : T.V → ℝ) : Prop :=
  (∀ v ∈ boundaryCellsMeeting T U, u v = uC (T.pos v)) ∧ discreteEnergy T U μ u < ⊤ ∧
    ∀ f : T.V → ℝ, (∀ v ∈ boundaryCellsMeeting T U, f v = uC (T.pos v)) →
      discreteEnergy T U μ u ≤ discreteEnergy T U μ f

end ParameterizedWalk
