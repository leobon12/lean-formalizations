import ParameterizedWalk.Frozen.StandingDomains
import ParameterizedWalk.Frozen.IsRevuzPCAF
import ParameterizedWalk.Frozen.HasFullSupport
import ParameterizedWalk.Frozen.IsTilingSequenceFor
import ParameterizedWalk.Frozen.ShapeCondition
import ParameterizedWalk.Frozen.IsStartSelection
import ParameterizedWalk.Frozen.IsParamWalk
import ParameterizedWalk.Frozen.StopTime
import ParameterizedWalk.Frozen.InterpolatedExitTime
import ParameterizedWalk.Frozen.InterpolatedPosition
import ParameterizedWalk.Frozen.TargetPath

/-!
# Frozen definition: `Theorem110Statement`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, Theorem 1.10, (1.18): PDF p. 5, txt l. 241–247; blueprint W1 Thm 1.10 (W1#04), W4 Thm 7.1, (7.1), Thm
7.D(a),(c); rulings W13, W19.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

open BouRabeeGwynne ReflectedWalk

namespace ParameterizedWalk

/-- **Theorem 1.10** (singular set not totally disconnected; `μ = λ`, shape condition):
walk families `𝓧 n` and couplings `Q n z` of `X^n` from `z^n` with `X` from `z`, such that for every `ε > 0`,
`sup_{z ∈ U} Q[sup_{t : X^n_{t∧τ^n_U} ≠ ∞} ‖X^n_{t∧τ^n_U} - X_{t∧τ_U}‖ ≥ ε] → 0` (index set of W1#04). The
supremum event is measured by outer measure. -/
def Theorem110Statement : Prop :=
  ∀ (d : ℕ) (U D : Set (Euc d)), StandingDomains d U D →
  ∀ (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G D), ShapeCondition G →
  ∀ s, IsStartSelection G U s →
  ∀ A, IsRevuzPCAF D (volume.restrict D) A → HasFullSupport D A →
  ∃ (𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) U))
      (Q : (n : ℕ) → Euc d → Measure ((𝓧 n).Ω × BrownianPath d)),
    (∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) U (volume.restrict D) (𝓧 n)) ∧
    (∀ᶠ n in atTop, ∀ z ∈ U, IsProbabilityMeasure (Q n z) ∧
      (Q n z).map Prod.fst = (𝓧 n).P (s n z) ∧ (Q n z).map Prod.snd = euclideanWienerLaw d) ∧
    ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ z ∈ U,
      Q n z {p | ENNReal.ofReal ε ≤
        ⨆ t ∈ {t : ℝ≥0 | (𝓧 n).X (stopTime t (interpolatedExitTime
              (fun v : closedCellsMeeting (G n) U => (G n).pos v) U ((𝓧 n).trajectory p.1))) p.1 ≠ none},
          edist (interpolatedPosition (fun v : closedCellsMeeting (G n) U => (G n).pos v)
              ((𝓧 n).trajectory p.1)
              (stopTime t (interpolatedExitTime (fun v : closedCellsMeeting (G n) U => (G n).pos v) U
                ((𝓧 n).trajectory p.1))))
            ((targetPath U D A z p.2).path t)}
        ≤ ENNReal.ofReal η

end ParameterizedWalk
