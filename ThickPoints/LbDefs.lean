import ThickPoints.StatementBDefs
import NonposCharge.Defs.S05
import NonposCharge.Defs.S16
import NonposCharge.Defs.Crossing

/-!
# Statements of the steps L2a and L2 (Section 10)

The statements are those of `SkelRT6.lean`. The library weighs a path by `e^{+ξ·field}`; `bandTime n = n log 2`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge
open scoped unitInterval NNReal ENNReal

namespace ThickPoints.Lb

/-- "`D_n` is at most of order `c`": `D_n ≤ e^{(c+ε) t_n}` for every `ε > 0` and all large `n`. -/
def AtMost (D : ℕ → ℝ≥0∞) (c : ℝ) : Prop := ∀ ε > 0, ∀ᶠ n : ℕ in atTop, D n ≤ ENNReal.ofReal (Real.exp ((c + ε) * bandTime n))

/-- L2a: two points of a connected open set lie in the core of a good geometry inside it. -/
def StL2a : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ U : Set (Space d), IsOpen U → IsConnected U → ∀ x ∈ U, ∀ y ∈ U, ∃ G : Geometry d, x ∈ G.core ∧ y ∈ G.core ∧ G.dom ⊆ U

/-- L2: inserted endpoints, charge `≤ 0`, one strength `b > -charge`. -/
def StL2 : Prop :=
  ∀ {d : ℕ} [NeZero d], 3 ≤ d → ∀ (K : NoiseKernel d) {ξ : ℝ}, 0 < ξ → charge K ξ ≤ 0 → ∀ (G : Geometry d) {b : ℝ}, 0 ≤ b → 0 < charge K ξ + b →
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ x ∈ G.core, ∀ y ∈ G.core,
      ∀ᵐ ω ∂P, AtMost (fun n => weightedDistanceIn ξ (S.insertedB b (n : ℝ≥0) x y ω) G.dom x y) (-1 + ξ * charge K ξ)

end ThickPoints.Lb
