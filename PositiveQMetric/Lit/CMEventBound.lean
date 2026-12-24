import HigherDimLQGMetric.CM.Holder

/-!
# The Gaussian change-of-measure estimate used in Section 13

The exponent is the paper's α, rather than a conjugate Hölder exponent.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped ENNReal
open HigherDimLFPP (Rd)
open HigherDimLQGMetric

namespace PositiveQMetric.Lit

/-- The event bound in Proposition 13.31, page 85, and Proposition 13.45,
page 97. The explicit constant depends only on α and the dual CM bound. -/
theorem cameronMartin_event_bound_of_bound {d : ℕ} (hd : 2 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hh : IsNormalizedLGF h P)
    (F : C(Rd d, ℝ)) {C : ℝ} (hF : IsCMBounded F C)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (A : Set (DistRd d)) (hA : MeasurableSet A) :
    P {ω | h ω ∈ A} ≤
      ENNReal.ofReal (Real.exp (α * C ^ 2 / (2 * (1 - α)))) *
        P {ω | shiftNorm (h ω) F ∈ A} ^ α := by
  let p : ℝ := (1 - α)⁻¹
  have hp : 1 < p := (one_lt_inv₀ (by linarith : 0 < 1 - α)).2 (by linarith)
  have hexponent : 1 - p⁻¹ = α := by simp [p]
  have hconstant : (p - 1) / 2 * C ^ 2 = α * C ^ 2 / (2 * (1 - α)) := by
    dsimp [p]
    field_simp [sub_ne_zero.mpr (ne_of_gt hα1)]
    ring
  simpa only [hexponent, hconstant] using lemma71 hd hh F hF hp A hA

end PositiveQMetric.Lit
