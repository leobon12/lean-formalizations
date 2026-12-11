import ParameterizedWalk.Frozen.StandingDomains
import ParameterizedWalk.Frozen.IsTilingSequenceFor
import ParameterizedWalk.Frozen.DecayCondition
import ParameterizedWalk.Frozen.IsC1HolderOn
import ParameterizedWalk.Frozen.IsWeakSolution
import ParameterizedWalk.Frozen.HasBoundedDensity
import ParameterizedWalk.Frozen.ShapeCondition
import ParameterizedWalk.Frozen.IsDiscreteEnergyMinimizer
import ParameterizedWalk.Frozen.ClosedCellsMeeting

/-!
# Frozen definition: `Theorem114Statement`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, Theorem 1.14, (1.21), (1.22): PDF p. 6, txt l. 300–315; blueprint W1 Setup 1.5, Thm 1.14, Lemma 1.5.A, W3 Prop
5.2, Thm 5.4.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

open BouRabeeGwynne

namespace ParameterizedWalk

/-- **Theorem 1.14** (`L^∞` convergence for infinite tilings, `ν = 0`). -/
def Theorem114Statement : Prop :=
  ∀ (d : ℕ) (U D : Set (Euc d)), StandingDomains d U D →
  ∀ (G : ℕ → OrthogonalTiling d), IsTilingSequenceFor G D →
  ∀ (μ : Measure (Euc d)) (δ C : ℝ), 0 < δ → μ Dᶜ = 0 → DecayCondition D μ δ C →
  ∀ uC : Euc d → ℝ, IsC1HolderOn uC D (1 - δ).toNNReal → IsWeakSolution D μ 0 0 uC →
    ((d = 2 ∧ HasBoundedDensity D μ) ∨ ShapeCondition G) →
    (∀ᶠ n in atTop, ∃ u, IsDiscreteEnergyMinimizer (G n) U μ uC u) ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ u, IsDiscreteEnergyMinimizer (G n) U μ uC u →
      ∀ v ∈ closedCellsMeeting (G n) U, |u v - uC ((G n).pos v)| ≤ η

end ParameterizedWalk
