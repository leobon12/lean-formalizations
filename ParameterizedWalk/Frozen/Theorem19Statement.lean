import ParameterizedWalk.Frozen.StandingDomains
import ParameterizedWalk.Frozen.IsRevuzPCAF
import ParameterizedWalk.Frozen.HasFullSupport
import ParameterizedWalk.Frozen.IsTilingSequenceFor
import ParameterizedWalk.Frozen.ShapeCondition
import ParameterizedWalk.Frozen.SingularSet
import ParameterizedWalk.Frozen.IsStartSelection
import ParameterizedWalk.Frozen.UniformWalkConvergence

/-!
# Frozen definition: `Theorem19Statement`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, Theorem 1.9: PDF p. 5, txt l. 229–235; blueprint W1 Thm 1.9, W4 Thm 7.D(b),(c); rulings W8, W15–W18, W20.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

open BouRabeeGwynne ReflectedWalk

namespace ParameterizedWalk

/-- **Theorem 1.9** (uniform convergence for infinite tilings, `μ = λ`). -/
def Theorem19Statement : Prop :=
  ∀ (d : ℕ) (U D : Set (Euc d)), StandingDomains d U D →
  ∀ (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G D),
    (d = 2 ∨ (ShapeCondition G ∧ ∀ n, IsTotallyDisconnected (singularSet (G n)))) →
  ∀ s, IsStartSelection G U s →
  ∀ A, IsRevuzPCAF D (volume.restrict D) A → HasFullSupport D A →
    UniformWalkConvergence G hG.locallyFinite (volume.restrict D) U D A s

end ParameterizedWalk
