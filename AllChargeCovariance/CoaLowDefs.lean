import AllChargeCovariance.CoaDefs
import AllChargeCovariance.SkeDefs

/-!
# Definitions: (C2) for the pulled-back metric at one label

`LabelTail K ξ X R₀`: for every chart `ψ_p`, `|p| ≥ R₀`, every centre `z` and every depth `j ≥ 8`, the label `(z, j)` satisfies (C2) for `M` with the constant `L`, in the sense `Ske.LabelLower` (literally
`Certified.lower` for one metric), outside an event of probability `C 2^{-K'L}`; every exponent `K'` is allowed, and `C` does not depend on `p`, `z`, `j`, `L`, `S`.

`UnitTail K ξ X R₀`: the escape distance of `M` at unit scale has a tail smaller than every power (`-log` of it has all exponential moments), uniformly in the chart. It is the analogue of `Cer.InverseTail` for `M`; all labels are reduced to it by the
zoom and the Weyl law of `Pul.PullTheory`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open PositiveQMetric HigherDimLQGMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal

namespace AllChargeCovariance.Coa

variable {d : ℕ} [NeZero d]

/-- **(C2) at one label.** -/
def LabelTail (K : NoiseKernel d) (ξ : ℝ) (X : Distribution d → LSCMetric (Space d)) (R₀ : ℝ) : Prop :=
  ∀ K' : ℝ, 0 ≤ K' → ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {p : Space d} (hp : p ≠ 0), R₀ ≤ ‖p‖ →
    ∀ M : Ω → ExtMetric (Space d), Ske.IsChartMet X (charge K ξ) hp P S.Hfine M → ∀ (z : Space d) (j L : ℕ), 8 ≤ j → 1 ≤ L →
      P {ω | ¬ Ske.LabelLower ξ (charge K ξ) (Cer.kapX K ξ) (S.levels ω) (M ω) L z j} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(K' * L)))

/-- The escape distance at unit scale of the metric pulled back to any window `W ⊇ cbox 0 8`: every exponential rate `a`. -/
def UnitTail (K : NoiseKernel d) (ξ : ℝ) (X : Distribution d → LSCMetric (Space d)) (R₀ : ℝ) : Prop :=
  ∀ a : ℝ, 0 ≤ a → ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {p : Space d} (hp : p ≠ 0), R₀ ≤ ‖p‖ →
    ∀ W : Set (Space d), IsCompact W → cbox 0 8 ⊆ W → W ⊆ Cha.away p → ∀ M : Ω → ExtMetric (Space d), Pul.IsPullMet X (charge K ξ) (Cha.chart hp) W P S.Hfine M → ∀ v : ℝ, 0 ≤ v →
      P {ω | (⨅ x ∈ cbox (0 : Space d) 3, ⨅ y ∈ (obox x (1 / 4))ᶜ, M ω (x, y)) < ENNReal.ofReal (Real.exp (-v))} ≤ ENNReal.ofReal (C * Real.exp (-(a * v)))

end AllChargeCovariance.Coa
