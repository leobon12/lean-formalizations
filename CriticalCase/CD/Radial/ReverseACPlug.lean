import CriticalCase.CD.Radial.PastSup
import CriticalCase.CD.Radial.ReverseAC

/-!
# REV, unconditional (PLAN-CD-ENDGAME step REV)

`critLaw_null_of_barrierEnvLaw_null` (reverse absolute continuity: a set null for every barrier environment law `Q_L` is
`P_*`-null), from `critLaw_null_of_barrierEnvLaw_null_of` (P-CD-E-REV) with PASTSUP's landed `ae_bddAbove_critPastLaw`
(P-CD-E-PASTSUP); the term rehearsed in `planning/drafts/P-CD-E-PASTSUP/RevPlug.lean`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

namespace CriticalCase.CD.Radial

open ConformalDimension ConformalDimension.Radial HigherDimLQGMetric

/-- STEP REV: reverse absolute continuity of `P_*` with respect to the barrier environment laws. -/
theorem critLaw_null_of_barrierEnvLaw_null {d : ℕ} [NeZero d] {ξ : ℝ} (hξ : 0 < ξ) {B : Set (envSpace d)}
    (hB : ∀ L : ℕ, 1 ≤ L → ∀ Q : Measure C(ℝ≥0, ℝ), CriticalCase.Prob.IsQL L Q →
      barrierEnvLaw d Q (Field.residualLaw d) B = 0) :
    critLaw d ξ (Field.residualLaw d) B = 0 :=
  critLaw_null_of_barrierEnvLaw_null_of ae_bddAbove_critPastLaw hξ hB

end CriticalCase.CD.Radial
