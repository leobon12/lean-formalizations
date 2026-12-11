import ParameterizedWalk.Frozen.StandingDomains
import ParameterizedWalk.Frozen.IsTilingSequenceFor
import ParameterizedWalk.Frozen.DecayCondition
import ParameterizedWalk.Frozen.IsC1HolderOn
import ParameterizedWalk.Frozen.IsWeakSolution
import ParameterizedWalk.Frozen.HasBoundedDensity
import ParameterizedWalk.Frozen.HasBoundedSignedDensity
import ParameterizedWalk.Frozen.VolumeCondition
import ParameterizedWalk.Frozen.ShapeCondition
import ParameterizedWalk.Frozen.SolvesDiscretePDE
import ParameterizedWalk.Frozen.ClosedCellsMeeting

/-!
# Frozen definition: `Theorem113Statement`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, Theorem 1.13, (1.19), (1.20): PDF p. 6, txt l. 268–295; blueprint W1 Setup 1.5, Thm 1.13, Lemma 1.5.A, W3 Prop
5.2, Thms 5.4, 5.5; ruling W23 (`b ∈ L^∞` in case (2)).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

open BouRabeeGwynne

namespace ParameterizedWalk

/-- **Theorem 1.13** (`L^∞` convergence for finite tilings; blueprint Setup 1.5). The
finite signed measure is `ν = ν₁ - ν₂`; `μ`, `ν₁`, `ν₂` live on `D` and satisfy (1.14) with `δ ∈ (0,1)`;
`u_C ∈ C^{1,1-δ}_loc(D)` is a weak solution of `-Δu_C + u_C μ = ν`. -/
def Theorem113Statement : Prop :=
  ∀ (d : ℕ) (U D : Set (Euc d)), StandingDomains d U D →
  ∀ (G : ℕ → OrthogonalTiling d), IsTilingSequenceFor G D → (∀ n, Finite (G n).V) →
  ∀ (μ ν₁ ν₂ : Measure (Euc d)) (δ C : ℝ), 0 < δ → μ Dᶜ = 0 → ν₁ Dᶜ = 0 → ν₂ Dᶜ = 0 →
    DecayCondition D μ δ C → DecayCondition D ν₁ δ C → DecayCondition D ν₂ δ C →
  ∀ uC : Euc d → ℝ, IsC1HolderOn uC D (1 - δ).toNNReal → IsWeakSolution D μ ν₁ ν₂ uC →
    ((d = 2 ∧ HasBoundedDensity D μ ∧ HasBoundedSignedDensity D ν₁ ν₂) ∨
      (VolumeCondition G ∧ HasBoundedDensity D μ ∧ HasBoundedSignedDensity D ν₁ ν₂) ∨
      ShapeCondition G) →
    (∀ᶠ n in atTop, ∃ u, SolvesDiscretePDE (G n) U μ ν₁ ν₂ uC u) ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ u, SolvesDiscretePDE (G n) U μ ν₁ ν₂ uC u →
      ∀ v ∈ closedCellsMeeting (G n) U, |u v - uC ((G n).pos v)| ≤ η

end ParameterizedWalk
