import ThickPoints.StatementBDefs
import HigherDimLQGMetric.DGZ.Functionals
import PositiveQMetric.Field.LFPP

/-! The statement of the step L9 (Section 10), as in `SkelRT6.lean`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open HigherDimLQGMetric.DGZ (acrossDist lfppSetDist)
open scoped unitInterval NNReal ENNReal

namespace ThickPoints.Li

/-- L9: the distances of the statements are those of the libraries (weight `e^{ξ·(-f)}`). -/
def StL9 : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {ξ : ℝ} (f : Space d → ℝ), 0 < ξ → Continuous f →
    (∀ U : Set (Space d), IsOpen U → ∀ x y, passageDist ξ f (pathsBetween {x} {y} U) = weightedDistanceIn ξ (fun z => -f z) U x y) ∧
    passageDist ξ f (crossings d) = ENNReal.ofReal (acrossDist ξ (fun z => -f z) 0 2 1) ∧
    ∀ A B : Set (Space d), IsCompact A → IsCompact B → A.Nonempty → B.Nonempty → passageDist ξ f (pathsBetween A B univ) = ENNReal.ofReal (lfppSetDist ξ (fun z => -f z) univ A B)

end ThickPoints.Li
