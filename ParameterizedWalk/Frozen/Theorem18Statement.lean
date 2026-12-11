import ParameterizedWalk.Frozen.StandingDomains
import ParameterizedWalk.Frozen.IsAdmissible
import ParameterizedWalk.Frozen.IsTilingSequenceFor
import ParameterizedWalk.Frozen.VolumeCondition
import ParameterizedWalk.Frozen.ShapeCondition
import ParameterizedWalk.Frozen.IsStartSelection
import ParameterizedWalk.Frozen.UniformWalkConvergence

/-!
# Frozen definition: `Theorem18Statement`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, Theorem 1.8: PDF p. 5, txt l. 220–226; blueprint W1 Thm 1.8, W4 Thm 7.D(b),(c); rulings W8, W15–W18, W20.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

open BouRabeeGwynne ReflectedWalk

namespace ParameterizedWalk

/-- **Theorem 1.8** (uniform convergence for finite tilings). -/
def Theorem18Statement : Prop :=
  ∀ (d : ℕ) (U D : Set (Euc d)), StandingDomains d U D →
  ∀ μ : Measure (Euc d), IsAdmissible D μ →
  ∀ (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G D), (∀ n, Finite (G n).V) →
    ((d = 2 ∧ μ = volume.restrict D) ∨ (VolumeCondition G ∧ μ = volume.restrict D) ∨
      ShapeCondition G) →
  ∀ s, IsStartSelection G U s →
  ∀ A, IsRevuzPCAF D μ A → HasFullSupport D A →
    UniformWalkConvergence G hG.locallyFinite μ U D A s

end ParameterizedWalk
