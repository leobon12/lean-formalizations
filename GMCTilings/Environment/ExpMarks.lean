import Mathlib

/-!
# Moments of the mean-one exponential law

The marks `E_j` of T6's Lemma 7.1 are i.i.d. `Exp(1)`. Used: they are nonnegative, `E E = 1` and `E E² = 2 < ∞`. Mathlib has the law
(`ProbabilityTheory.expMeasure`) but not its moments; they are `Γ(k + 1) = k!` (`lintegral_pow_expMeasure`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace GMCTilings.Environment

lemma expMeasure_one_eq : expMeasure 1 = volume.withDensity (gammaPDF 1 1) := rfl

lemma gammaPDF_one_one {x : ℝ} (hx : 0 ≤ x) : gammaPDF 1 1 x = ENNReal.ofReal (exp (-x)) := by
  rw [gammaPDF_of_nonneg hx]
  simp

lemma measurable_gammaPDF_one : Measurable (gammaPDF 1 1) := (measurable_gammaPDFReal 1 1).ennreal_ofReal

lemma ae_nonneg_expMeasure : ∀ᵐ x ∂(expMeasure 1), 0 ≤ x := by
  rw [expMeasure_one_eq, ae_withDensity_iff measurable_gammaPDF_one]
  refine Filter.Eventually.of_forall fun x hx => ?_
  by_contra hneg
  exact hx (gammaPDF_of_neg (not_le.1 hneg))

lemma ae_ne_zero_volume : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
  rw [ae_iff]
  simp

/-- `E[E^k] = k!` for the mean-one exponential law. -/
lemma lintegral_pow_expMeasure (k : ℕ) : ∫⁻ x, ENNReal.ofReal (x ^ k) ∂(expMeasure 1) = (k.factorial : ℝ≥0∞) := by
  rw [expMeasure_one_eq, lintegral_withDensity_eq_lintegral_mul _ measurable_gammaPDF_one (by fun_prop)]
  have hsplit : (gammaPDF 1 1 * fun x => ENNReal.ofReal (x ^ k)) =ᵐ[volume]
      (Ioi (0 : ℝ)).indicator (fun x => ENNReal.ofReal (exp (-x) * x ^ k)) := by
    filter_upwards [ae_ne_zero_volume] with x hx0
    simp only [Pi.mul_apply, indicator]
    split_ifs with hx
    · rw [gammaPDF_one_one (le_of_lt hx), ← ENNReal.ofReal_mul (exp_pos _).le]
    · have hlt : x < 0 := lt_of_le_of_ne (not_lt.1 (by simpa using hx)) hx0
      rw [gammaPDF_of_neg hlt, zero_mul]
  rw [lintegral_congr_ae hsplit, lintegral_indicator measurableSet_Ioi]
  have hint : IntegrableOn (fun x : ℝ => exp (-x) * x ^ k) (Ioi 0) := by
    have := Real.GammaIntegral_convergent (s := (k : ℝ) + 1) (by positivity)
    refine this.congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only
    rw [add_sub_cancel_right, Real.rpow_natCast]
  rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_mem measurableSet_Ioi).mono fun x hx =>
    mul_nonneg (exp_pos _).le (pow_nonneg (le_of_lt hx) k))]
  have hG := Real.Gamma_eq_integral (s := (k : ℝ) + 1) (by positivity)
  have e : ∫ x in Ioi (0 : ℝ), exp (-x) * x ^ k = Real.Gamma ((k : ℝ) + 1) := by
    rw [hG]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [add_sub_cancel_right, Real.rpow_natCast]
  rw [e, Real.Gamma_nat_eq_factorial, ENNReal.ofReal_natCast]

lemma integral_id_expMeasure : ∫ x, x ∂(expMeasure 1) = 1 := by
  have h1 := lintegral_pow_expMeasure 1
  simp only [pow_one, Nat.factorial_one, Nat.cast_one] at h1
  rw [integral_eq_lintegral_of_nonneg_ae ae_nonneg_expMeasure measurable_id.aestronglyMeasurable, h1]
  simp

lemma memLp_id_expMeasure : MemLp id 2 (expMeasure 1) := by
  refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
  have h2 := lintegral_pow_expMeasure 2
  have e : (fun x : ℝ => ‖id x‖ₑ ^ (2 : ℝ≥0∞).toReal) = fun x => ENNReal.ofReal (x ^ 2) := by
    funext x
    simp only [id, ENNReal.toReal_ofNat]
    rw [← ofReal_norm_eq_enorm]
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [e, h2]
  simp

end GMCTilings.Environment
