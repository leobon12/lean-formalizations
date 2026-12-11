import PositiveQMetric.Prelim.E22ApproximationInput
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The literal smooth correction and pinning from (2.3), with the fixed
compact Gaussian tails supplied by Lemma 2.1. No quantiles are assumed. -/

set_option autoImplicit false
open MeasureTheory Set
open HigherDimLFPP
open scoped ENNReal

namespace PositiveQMetric

def E22PinningInput
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (stationary pinned : ℕ → Rd d → Ω → ℝ)
    (ν : ℕ → Measure (Rd d)) (g : Rd d → Ω → ℝ) (pin : Ω → ℝ)
    (R T : ℝ) : Prop :=
  (∀ n, IsProbabilityMeasure (ν n)) ∧
  (∀ n, ∀ᵐ y ∂ν n, y ∈ Osc.box (0 : Rd d) T) ∧
  (∀ n z ω, pinned n z ω = stationary n z ω + (∫ y, g (z - y) ω ∂ν n) - pin ω) ∧
  ∀ δ : ℝ≥0∞, 0 < δ → δ < 1 →
    ∃ A : ℝ, 0 < A ∧
      P {ω | ∃ z ∈ Osc.box (0 : Rd d) (R + T), A < |g z ω|} ≤ δ ∧
      P {ω | A < |pin ω|} ≤ δ

end PositiveQMetric
