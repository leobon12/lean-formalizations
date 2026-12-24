import ThickPoints.StatementBDefs
import AllChargeCovariance.StatementDefs

/-!
# Insertions for every kernel of Section 2 (paper.pdf, pages 3, 24, 27)

Sections 9 and 10 of the paper speak of the bands `H_n` and the covariances `C_n` of Section 2, for any admissible kernel `K` ("Here take the ball kernel" is said only for Section 9.2).
The two definitions here are those of `StatementBDefs.lean` for such a kernel; for the ball kernel they are `insertion` and `insertedHeight`. They are used in the theorems of `Proofs.lean` with `_kernel` in the name.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open scoped unitInterval ENNReal

namespace ThickPoints

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `C_n(z,x) + C_n(z,y)` for the covariance `C_n` of the bands of `K`. -/
def insertionK (K : Space d → ℝ) (n : ℕ) (x y z : Space d) : ℝ := bandCov K 0 n z x + bandCov K 0 n z y

/-- `B_j(β;x,y,U)` for the kernel `K`. -/
def insertedHeightK (K : Space d → ℝ) (β : ℝ) (x y : Space d) (U : Set (Space d)) (j : ℕ) (f : Space d → ℝ) : ℝ :=
  sSup (height (fun z => f z + β * insertionK K j x y z) '' pathsBetween {x} {y} U)

end ThickPoints
