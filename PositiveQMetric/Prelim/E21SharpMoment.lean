import PositiveQMetric.Prelim.E21BandMoment
import HigherDimLQGMetric.DGZ.FieldTails

/-! Lemma 2.5(1), sharp field. The cutoff is parametrized by `a` rather
than `m`; setting `a = 2^(-m)` gives the stated exponential-in-m bound. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set
open HigherDimLFPP

namespace PositiveQMetric

/-- The sharp-field absolute supremum has exponential moments growing at
most exponentially in the logarithmic cutoff. The constant is uniform in
the white-noise realization, continuous version, and deterministic center. -/
theorem sharp_field_exp_sup_abs
    {d : ℕ} [NeZero d] {κ : Rd d → ℝ} (hκ : IsLFPPKernel κ)
    {R u : ℝ} (hR : 0 ≤ R) (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ},
      IsWhiteNoise P W → ∀ {a : ℝ}, 0 < a → a ≤ 1 →
      ∀ {H : Rd d → Ω → ℝ}, IsBandVersion P W κ a 1 H → ∀ x₀ : Rd d,
      Integrable (fun ω => Real.exp (u * (⨆ z : Osc.box x₀ R, |H z ω|))) P ∧
        ∫ ω, Real.exp (u * (⨆ z : Osc.box x₀ R, |H z ω|)) ∂P ≤
          Real.exp (C * (Real.log (1 / a) + 1)) := by
  obtain ⟨L₀, hL₀, hinc⟩ := exists_norm_bandVec_sub_sq_le hκ
  let L := L₀ + 1
  have hL : 0 < L := by dsimp [L]; linarith
  let c₂ := (d : ℝ) * Real.log (2 * R + 1)
  have hc₂ : 0 ≤ c₂ := mul_nonneg (Nat.cast_nonneg d)
    (Real.log_nonneg (by linarith))
  let A := Real.sqrt (2 * d)
  let B := Real.sqrt (2 * (1 + c₂)) +
    2 * Real.sqrt (Real.pi ^ 2 * (Real.sqrt (d : ℝ) ^ 2 * L) / 8) * Real.sqrt (d : ℝ)
  let D := Osc.blockConst d L (Real.sqrt (d : ℝ)) +
    2 * Real.sqrt (Real.pi ^ 2 * (Real.sqrt (d : ℝ) ^ 2 * L) / 8) * Real.sqrt (1 + c₂)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD : 0 ≤ D := add_nonneg
    (Osc.blockConst_nonneg d (Real.sqrt_nonneg _)) (by positivity)
  let C := 1 + Real.log 2 + u * (A + B + D) + u ^ 2 / 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun {Ω} _ {P W} hW {a} ha ha1 {H} hH x₀ => ?_⟩
  let v := Real.log (1 / a)
  have hv : 0 ≤ v := Real.log_nonneg ((one_le_div ha).mpr ha1)
  have hv1 : 1 ≤ v + 1 := by linarith
  have hℓ : (d : ℝ) * Real.log (2 * R / a + 1) ≤ d * (v + 1) + c₂ := by
    have h := HigherDimLQGMetric.DGZ.log_two_mul_div_add_one_le ha ha1 hR
    simp only [mul_one] at h
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    dsimp [v, c₂]
    nlinarith [mul_le_mul_of_nonneg_left h hd]
  have hm : SupB.supMean d L (v + 1) (d * (v + 1) + c₂) ≤
      (A + B + D) * (v + 1) := by
    have h := HigherDimLQGMetric.DGZ.supMean_le_sharp d
      (L := L) (v := v + 1) (c₂ := c₂) (by linarith) hc₂
    change SupB.supMean d L (v + 1) (d * (v + 1) + c₂) ≤
      A * (v + 1) + B * Real.sqrt (v + 1) + D at h
    have hs : Real.sqrt (v + 1) ≤ v + 1 := by
      apply (Real.sqrt_le_iff).mpr
      constructor
      · linarith
      · nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hs hB,
      mul_le_mul_of_nonneg_left hv1 hD]
  have hinc' : ∀ z w : Rd d,
      ‖bandVec κ a 1 z - bandVec κ a 1 w‖ ^ 2 ≤ L * ‖z - w‖ ^ 2 / a ^ 2 := by
    intro z w
    refine (hinc a ha 1 z w).trans ?_
    gcongr
    dsimp [L]
    linarith
  obtain ⟨hi, he⟩ := band_exp_sup_abs hκ hW ha ha1 hH hL hinc'
    (V := v + 1) (by linarith) (by change v ≤ v + 1; linarith) x₀ hR hℓ hu.le
  refine ⟨hi, he.trans ?_⟩
  calc
    _ = Real.exp (Real.log 2 +
        (u * SupB.supMean d L (v + 1) (d * (v + 1) + c₂) + u ^ 2 * (v + 1) / 2)) := by
      symm
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    _ ≤ Real.exp (C * (v + 1)) := by
      apply Real.exp_le_exp.mpr
      have huM := mul_le_mul_of_nonneg_left hm hu.le
      dsimp [C]
      nlinarith [mul_le_mul_of_nonneg_left hv1 hlog2.le]

end PositiveQMetric

#print axioms PositiveQMetric.sharp_field_exp_sup_abs
