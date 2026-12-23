import NonposCharge.Defs.S03
import PositiveQMetric.S05.B_CoarseInfimum

/-!
# Lower tail of the infimum of `H_t`, real `t ≥ 0`

Used in step 4 of the proof of Lemma 3.4 (`lem:invtail`). The library has the statement for integer cutoffs only
(`sharp_infimum_lower_tail`); the proof is the same.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Metric
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ} [NeZero d]

theorem infimum_lower_tail (K : NoiseKernel d) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0) (u : ℝ), 0 ≤ u →
      P {ω | ∃ x ∈ closedBall (0 : Space d) R, S.H 0 t x ω < -C * ((t : ℝ) + 1) - u} ≤
        ENNReal.ofReal (2 * Real.exp (-u ^ 2 / (2 * C * ((t : ℝ) + 1)))) := by
  obtain ⟨C₁, hC₁, hmean⟩ := sharp_field_enlarged_sup_mean K.2 hR
  refine ⟨C₁ + 1, by linarith, fun {Ω} _ {P} S t u hu => ?_⟩
  have := S.isProbabilityMeasure
  have hL0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have ht0 : (0 : ℝ) ≤ t := t.coe_nonneg
  rcases ht0.eq_or_lt with ht | ht
  · have hempty : {ω | ∃ x ∈ closedBall (0 : Space d) R, S.H 0 t x ω < -(C₁ + 1) * ((t : ℝ) + 1) - u} = ∅ := by
      refine eq_empty_of_forall_notMem fun ω ⟨x, _, h⟩ => ?_
      rw [← ht, S.band_self] at h
      nlinarith
    rw [hempty, measure_empty]
    exact zero_le
  · have hH := S.band 0 t ht
    rw [neg_zero, Real.rpow_zero] at hH
    set a := (2 : ℝ) ^ (-(t : ℝ)) with ha
    have ha0 : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
    have ha1 : a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have hloga : Real.log (1 / a) = t * Real.log 2 := by
      rw [one_div, Real.log_inv, ha, Real.log_rpow (by norm_num)]
      ring
    have hlogpos : 0 < Real.log (1 / a) := by rw [hloga]; positivity
    rw [← mul_one R]
    set F : (Space d → ℝ) → ℝ := fun f => -⨆ z : closedBall (0 : Space d) (R * 1), -f z with hF
    have hFlip : HigherDimLQGMetric.DGZ.IsSupLipschitzOn (closedBall (0 : Space d) (R * 1)) 1 F :=
      B_isSupLipschitzOn_negSupNeg (by positivity)
    obtain ⟨_, hint⟩ := hmean (HigherDimLQGMetric.DGZ.isWhiteNoise_neg S.whiteNoise) ha0 ha1 ha1 (HigherDimLQGMetric.DGZ.isBandVersion_neg hH) 0
    have hmeanK : -(C₁ + 1) * ((t : ℝ) + 1) ≤ ∫ ω, F (fun z => S.H 0 t z ω) ∂P := by
      have h1 : -(C₁ * (Real.log (1 / a) + 1)) ≤ ∫ ω, F (fun z => S.H 0 t z ω) ∂P := by
        simp only [hF]
        rw [integral_neg]
        linarith
      refine le_trans ?_ h1
      rw [hloga]
      have : C₁ * ((t : ℝ) * Real.log 2 + 1) ≤ C₁ * ((t : ℝ) + 1) := mul_le_mul_of_nonneg_left (by nlinarith) hC₁.le
      nlinarith
    have hconc := HigherDimLQGMetric.DGZ.measure_abs_sub_integral_ge_le_of_isSupLipschitzOn
      K.2 S.whiteNoise ha0 ha1 hH (isCompact_closedBall (0 : Space d) (R * 1)) hFlip hu
    refine (measure_mono ?_).trans (hconc.trans (ENNReal.ofReal_le_ofReal ?_))
    · rintro ω ⟨x, hx, hlt⟩
      have hb : BddAbove (range fun z : closedBall (0 : Space d) (R * 1) => -S.H 0 t z ω) := by
        refine ((isCompact_closedBall (0 : Space d) (R * 1)).image (hH.continuous ω).neg).bddAbove.mono ?_
        rintro _ ⟨z, rfl⟩
        exact ⟨z, z.2, rfl⟩
      have hFx : F (fun z => S.H 0 t z ω) ≤ S.H 0 t x ω := by
        simp only [hF]
        have := le_ciSup hb ⟨x, hx⟩
        simp only at this
        linarith
      simp only [mem_ofPred_eq]
      rw [abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      linarith
    · apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      rw [one_pow, mul_one, neg_div, neg_div, neg_le_neg_iff]
      apply div_le_div_of_nonneg_left (sq_nonneg u) (by positivity)
      rw [hloga]
      nlinarith

end NonposCharge.Proofs
