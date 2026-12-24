import ThickPoints.StatementBDefs
import HigherDimLQGMetric.DGZ.ConcentrationFunctionals

/-!
# Steps L4 and L5b: the statements, as in `SkelRT6.lean`

L4 is (2.2) of the paper, the bounds for the logarithmic potentials `C_n(·,x) = bandCov K 0 n · x`. L5b is the lower bound for the inserted distances, for all real `β`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open HigherDimLQGMetric.DGZ (acrossDist lfppSetDist)
open HigherDimLFPP.DGZ (cbox)
open scoped unitInterval NNReal ENNReal

namespace ThickPoints.Lh

/-- "`D_n` is at least of order `c`". -/
def AtLeast (D : ℕ → ℝ≥0∞) (c : ℝ) : Prop := ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (Real.exp ((c - ε) * bandTime n)) ≤ D n

/-- L4: (2.2), the bounds for the potentials. -/
def StL4 : Prop :=
  ∀ {d : ℕ} (K : Space d → ℝ), IsBandKernel K → ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, ∀ (n : ℕ) (x z : Space d),
    0 ≤ bandCov K 0 n z x ∧ bandCov K 0 n z x ≤ bandTime n ∧ (z ≠ x → bandCov K 0 n z x ≤ max 0 (Real.log (1 / ‖z - x‖)) + M) ∧
      ∀ k ≤ n, ‖z - x‖ ≤ R * (2 : ℝ)⁻¹ ^ k → bandTime k - M ≤ bandCov K 0 n z x

/-- L5b: lower bounds for the inserted distances from one shell about `x` and the field near `x`, all `β` at once. -/
def StL5b : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {ξ a ρ : ℝ} {x y : Space d} (f : ℕ → Space d → ℝ), 0 < ξ → 0 < ρ → y ∉ cbox x (2 * ρ) → (∀ n, Continuous (f n)) →
    (∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ z, ‖z - x‖ ≤ (2 : ℝ)⁻¹ ^ n → |f n z| ≤ δ * n) →
    AtLeast (fun n => ENNReal.ofReal (acrossDist ξ (fun z => -f n z) x (2 * ρ) ρ)) (-1 - ξ * a) →
    ∀ (β : ℝ) (U : Set (Space d)), AtLeast (fun n => passageDist ξ (fun z => f n z + β * insertion n x y z) (pathsBetween {x} {y} U)) (-1 - ξ * min a β)

end ThickPoints.Lh
