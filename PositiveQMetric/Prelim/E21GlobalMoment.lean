import PositiveQMetric.Prelim.E21FieldMoment
import PositiveQMetric.Prelim.E21LinearMean

/-! Lemma 2.5(1) for an abstract regularized isonormal field. These are
covariance hypotheses for either cutoff, including terminal convolution;
they are not assumed supremum or moment conclusions. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set
open HigherDimLFPP

namespace PositiveQMetric

/-- Linear logarithmic point variance and cutoff-scale kernel increments
give exponential-in-log-cutoff supremum moments. -/
theorem isonormal_field_global_exp_sup_abs
    {d : ℕ} [NeZero d] {L V₀ R u : ℝ}
    (hL : 0 < L) (hV₀ : 0 < V₀) (hR : 0 ≤ R) (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ},
      IsWhiteNoise P W → ∀ {a : ℝ}, 0 < a → a ≤ 1 →
      ∀ v : Rd d → WN d,
      (∀ z, ‖v z‖ ^ 2 ≤ V₀ * (Real.log (1 / a) + 1)) →
      (∀ z w, ‖v z - v w‖ ^ 2 ≤ L * ‖z - w‖ ^ 2 / a ^ 2) →
      ∀ X : Rd d → Ω → ℝ,
      (∀ ω, Continuous fun z => X z ω) → (∀ z, Measurable (X z)) →
      (∀ z, X z =ᵐ[P] W (v z)) → ∀ x₀ : Rd d,
      Integrable (fun ω => Real.exp (u * (⨆ z : Osc.box x₀ R, |X z ω|))) P ∧
        ∫ ω, Real.exp (u * (⨆ z : Osc.box x₀ R, |X z ω|)) ∂P ≤
          Real.exp (C * (Real.log (1 / a) + 1)) := by
  let V₁ := max V₀ 1
  have hV₁ : 1 ≤ V₁ := le_max_right _ _
  have hV₁p : 0 < V₁ := by linarith
  let c := (d : ℝ) * Real.log (2 * R + 1)
  have hc : 0 ≤ c := mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by linarith))
  obtain ⟨C₀, hC₀, hmean⟩ := supMean_le_linear d L hc
  let C := 2 * u + u * C₀ * V₁ + V₁ * (u + 1) ^ 2 / 2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun {Ω} _ {P W} hW {a} ha ha1 v hvV hvL X hXc hXm hX x₀ => ?_⟩
  let w := Real.log (1 / a) + 1
  have hw : 1 ≤ w := by
    have := Real.log_nonneg ((one_le_div ha).mpr ha1)
    dsimp [w]
    linarith
  have hw0 : 0 < w := by linarith
  let V := V₁ * w
  have hV : 1 ≤ V := one_le_mul_of_one_le_of_one_le hV₁ hw
  have hVp : 0 < V := by linarith
  have hvV' : ∀ z, ‖v z‖ ^ 2 ≤ V := fun z => (hvV z).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hw0.le)
  have hℓ : (d : ℝ) * Real.log (2 * R / a + 1) ≤ d * V + c := by
    have h := HigherDimLQGMetric.DGZ.log_two_mul_div_add_one_le ha ha1 hR
    simp only [mul_one] at h
    have hwV : w ≤ V := le_mul_of_one_le_left hw0.le hV₁
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    dsimp [w, c] at *
    nlinarith [mul_le_mul_of_nonneg_left h hd, mul_le_mul_of_nonneg_left hwV hd]
  have hmeanV : SupB.supMean d L V (d * V + c) ≤ C₀ * V := by
    have h := hmean (v := V - 1) (by linarith)
    simpa only [sub_add_cancel] using h
  have hM : SupB.supMean d L V (d * Real.log (2 * R / a + 1)) ≤ C₀ * V :=
    (SupB.supMean_mono d le_rfl hℓ).trans hmeanV
  obtain ⟨hi, he⟩ := isonormal_field_exp_sup_abs hW v ha hL hVp hvV' hvL hXc hXm hX x₀ hR hu
  refine ⟨hi, he.trans ?_⟩
  calc
    _ ≤ Real.exp (2 * u) * Real.exp (u * (C₀ * V) + V * (u + 1) ^ 2 / 2) :=
      mul_le_mul (by linarith [Real.add_one_le_exp (2 * u)])
        (Real.exp_le_exp.mpr (add_le_add (mul_le_mul_of_nonneg_left hM hu.le) le_rfl))
        (by positivity) (by positivity)
    _ = Real.exp (2 * u + (u * (C₀ * V) + V * (u + 1) ^ 2 / 2)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (C * w) := by
      apply Real.exp_le_exp.mpr
      dsimp [C, V]
      nlinarith [mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2 * u)]

end PositiveQMetric

#print axioms PositiveQMetric.isonormal_field_global_exp_sup_abs
