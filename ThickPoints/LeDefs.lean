import ThickPoints.StatementBDefs
import NonposCharge.Defs.S16
import NonposCharge.Defs.Crossing

/-!
# Point to point, charge `> 0`, all real `β`: the statement (step L3)

`AtMost` and `StL3` are those of `SkelRT6.lean`. `S.insertedB β n x y = H_n - β C_n(·,x) - β C_n(·,y)`, `Q = NonposCharge.charge K ξ`, `t_n = bandTime n = n log 2`.
The domain `V` does not depend on the noise, nor on `β` and `n`; the event does not depend on `β`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge
open scoped NNReal ENNReal

namespace ThickPoints.Le

/-- "`D_n` is at most of order `c`": `D_n ≤ e^{(c+ε) t_n}` for every `ε > 0` and all large `n`. -/
def AtMost (D : ℕ → ℝ≥0∞) (c : ℝ) : Prop := ∀ ε > 0, ∀ᶠ n : ℕ in atTop, D n ≤ ENNReal.ofReal (Real.exp ((c + ε) * bandTime n))

/-- L3: point to point for charge `> 0`, all real `β` at once, in a bounded open part of `U`. -/
def StL3 : Prop :=
  ∀ {d : ℕ} [NeZero d], 3 ≤ d → ∀ (K : NoiseKernel d) {ξ : ℝ}, 0 < ξ → 0 < charge K ξ → ∀ U : Set (Space d), IsOpen U → IsConnected U → ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
    ∃ V ⊆ U, IsOpen V ∧ Bornology.IsBounded V ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ᵐ ω ∂P, ∀ β : ℝ,
      AtMost (fun n => weightedDistanceIn ξ (S.insertedB β (n : ℝ≥0) x y ω) V x y) (-1 - ξ * min (-charge K ξ) β)

/-- L3 for probability spaces in any universe. -/
def StL3u.{w} : Prop :=
  ∀ {d : ℕ} [NeZero d], 3 ≤ d → ∀ (K : NoiseKernel d) {ξ : ℝ}, 0 < ξ → 0 < charge K ξ → ∀ U : Set (Space d), IsOpen U → IsConnected U → ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
    ∃ V ⊆ U, IsOpen V ∧ Bornology.IsBounded V ∧ ∀ {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ᵐ ω ∂P, ∀ β : ℝ,
      AtMost (fun n => weightedDistanceIn ξ (S.insertedB β (n : ℝ≥0) x y ω) V x y) (-1 - ξ * min (-charge K ξ) β)

end ThickPoints.Le
