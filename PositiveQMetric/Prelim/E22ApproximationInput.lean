import HigherDimLFPP.Field.SupBounds

/-! The field-supremum approximation estimate owned by §2.1 (Lemma 2.6).
Tags may encode sharp/convolution cutoffs and a bounded fractional part.
No distance, geometry comparison, quantile, or exponent is assumed here. -/

set_option autoImplicit false
open MeasureTheory Set
open HigherDimLFPP
open scoped ENNReal

namespace PositiveQMetric

/-- The exact external field-error input used by E-22. `base n` is the sharp
field at time `n+1`; `field tag n` is an approximation with a bounded cutoff
shift. Uniformity in tags is part of the supremum estimate of Lemma 2.6. -/
def E22ApproximationInput
    {d : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (base : ℕ → Rd d → Ω → ℝ)
    (field : α → ℕ → Rd d → Ω → ℝ) (R : ℝ) : Prop :=
  ∀ δ : ℝ≥0∞, 0 < δ → δ < 1 →
    ∃ A : ℝ, 0 < A ∧ ∀ (tag : α) (n : ℕ),
      P {ω | ∃ z ∈ Osc.box (0 : Rd d) R,
        A * Real.sqrt ((n : ℝ) + 1) < |field tag n z ω - base n z ω|} ≤ δ

end PositiveQMetric
