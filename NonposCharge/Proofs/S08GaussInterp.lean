import NonposCharge.Defs.S08
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Lemma 8.4 (`lem:gauss`), the last assertion (Step 4): interpolation between `L¹` and `L²`

For every probability space: `2 ∫_0^∞ e^{-2u} ‖f‖²_{1+e^{-2u}} du ≤ 2a²/(1 + log(a/b))` if `‖f‖₁ ≤ b ≤ a`, `‖f‖₂ ≤ a`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {X : Type*} [MeasurableSpace X]

/-- `‖f‖²_{1+v} ≤ a² e^{-(1-v) log(a/b)}`, for `0 < v ≤ 1`. -/
theorem eLpNorm_sq_interp (μ : Measure X) {f : X → ℝ} (hf : AEStronglyMeasurable f μ) {a b v : ℝ}
    (h1 : eLpNorm f 1 μ ≤ ENNReal.ofReal b) (h2 : eLpNorm f 2 μ ≤ ENNReal.ofReal a) (hb : 0 < b) (hba : b ≤ a)
    (hv0 : 0 < v) (hv1 : v ≤ 1) :
    eLpNorm f (ENNReal.ofReal (1 + v)) μ ^ 2 ≤
      ENNReal.ofReal (a ^ 2 * Real.exp (-(Real.log (a / b) * (1 - v)))) := by
  have ha : 0 < a := hb.trans_le hba
  have hK : 0 < 1 + v := by linarith
  have e1 : ∫⁻ x, ‖f x‖ₑ ∂μ ≤ ENNReal.ofReal b := by rwa [eLpNorm_one_eq_lintegral_enorm] at h1
  have e2 : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal a ^ (2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at h2
    simp only [ENNReal.toReal_ofNat, one_div] at h2
    rwa [ENNReal.rpow_inv_le_iff (by norm_num)] at h2
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := μ) (f := fun x => ‖f x‖ₑ) (g := fun x => ‖f x‖ₑ ^ (2 : ℝ))
    hf.enorm (hf.enorm.pow_const _) (sub_nonneg.2 hv1) hv0.le (sub_add_cancel 1 v)
  have e3 : ∀ x, ‖f x‖ₑ ^ (1 - v) * (‖f x‖ₑ ^ (2 : ℝ)) ^ v = ‖f x‖ₑ ^ (1 + v) := fun x => by
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 hv1) (by positivity)]
    congr 1; ring
  simp only [e3] at h
  have h' : ∫⁻ x, ‖f x‖ₑ ^ (1 + v) ∂μ ≤ ENNReal.ofReal (b ^ (1 - v) * a ^ (2 * v)) := by
    refine h.trans ((mul_le_mul' (ENNReal.rpow_le_rpow e1 (sub_nonneg.2 hv1))
      (ENNReal.rpow_le_rpow e2 hv0.le)).trans (le_of_eq ?_))
    rw [← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_pos hb, ENNReal.ofReal_rpow_of_pos ha,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hb.le _)]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hK) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hK.le, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  refine (ENNReal.rpow_le_rpow h' (by positivity)).trans ?_
  rw [ENNReal.ofReal_rpow_of_pos (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hl : 0 ≤ Real.log (a / b) := Real.log_nonneg ((one_le_div hb).2 hba)
  have hld : Real.log (a / b) = Real.log a - Real.log b := Real.log_div ha.ne' hb.ne'
  rw [Real.rpow_def_of_pos (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_rpow hb, Real.log_rpow ha]
  have ha2 : a ^ 2 = Real.exp (2 * Real.log a) := by
    rw [two_mul, Real.exp_add, Real.exp_log ha, sq]
  rw [ha2, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have e4 : ((1 - v) * Real.log b + 2 * v * Real.log a) * (1 / (1 + v) * ((2 : ℕ) : ℝ)) =
      2 * Real.log a - Real.log (a / b) * (1 - v) * (2 / (1 + v)) := by
    rw [hld]; push_cast; field_simp; ring
  rw [e4]
  have h5 : 1 ≤ 2 / (1 + v) := by rw [le_div_iff₀ hK]; linarith
  have h6 : 0 ≤ Real.log (a / b) * (1 - v) := mul_nonneg hl (by linarith)
  nlinarith

/-- `2 ∫_0^∞ e^{-2u} e^{-ℓ(1-e^{-2u})} du ≤ 2/(1+ℓ)`. -/
theorem lintegral_exp_interp {l : ℝ} (hl : 0 ≤ l) :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (2 * Real.exp (-2 * u) * Real.exp (-(l * (1 - Real.exp (-2 * u))))) ≤
      ENNReal.ofReal (2 / (1 + l)) := by
  have hE : ∀ u : ℝ, HasDerivAt (fun u : ℝ => Real.exp (-2 * u)) (Real.exp (-2 * u) * -2) u := fun u => by
    simpa using ((hasDerivAt_id u).const_mul (-2)).exp
  have hlim : Tendsto (fun u : ℝ => Real.exp (-2 * u)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  rcases hl.eq_or_lt with rfl | hl0
  · have hd : ∀ u ∈ Ici (0 : ℝ), HasDerivAt (fun u : ℝ => -Real.exp (-2 * u)) (2 * Real.exp (-2 * u)) u := fun u _ =>
      (hE u).fun_neg.congr_deriv (by ring)
    have hn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ 2 * Real.exp (-2 * u) := fun u _ => by positivity
    have i := integral_Ioi_of_hasDerivAt_of_nonneg' hd hn hlim.neg
    have ii := integrableOn_Ioi_deriv_of_nonneg' hd hn hlim.neg
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one]
    rw [← ofReal_integral_eq_lintegral_ofReal ii (ae_of_all _ fun u => by positivity), i]
    apply ENNReal.ofReal_le_ofReal; norm_num
  · have hd : ∀ u ∈ Ici (0 : ℝ), HasDerivAt (fun u : ℝ => -(l⁻¹ * Real.exp (-(l * (1 - Real.exp (-2 * u))))))
        (2 * Real.exp (-2 * u) * Real.exp (-(l * (1 - Real.exp (-2 * u))))) u := fun u _ =>
      ((((hE u).const_sub 1).const_mul l).fun_neg.exp.const_mul l⁻¹).fun_neg.congr_deriv (by field_simp)
    have hn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ 2 * Real.exp (-2 * u) * Real.exp (-(l * (1 - Real.exp (-2 * u)))) :=
      fun u _ => by positivity
    have hlim' : Tendsto (fun u : ℝ => -(l⁻¹ * Real.exp (-(l * (1 - Real.exp (-2 * u)))))) atTop
        (𝓝 (-(l⁻¹ * Real.exp (-(l * (1 - 0)))))) :=
      ((Real.continuous_exp.tendsto _).comp (((hlim.const_sub 1).const_mul l).neg)).const_mul l⁻¹ |>.neg
    have i := integral_Ioi_of_hasDerivAt_of_nonneg' hd hn hlim'
    have ii := integrableOn_Ioi_deriv_of_nonneg' hd hn hlim'
    rw [← ofReal_integral_eq_lintegral_ofReal ii (ae_of_all _ fun u => by positivity), i]
    apply ENNReal.ofReal_le_ofReal
    have h1 : 1 - l ≤ (1 + l) * Real.exp (-l) := by
      have := Real.add_one_le_exp (-l)
      rcases le_total l 1 with h | h
      · nlinarith [Real.exp_pos (-l)]
      · nlinarith [Real.exp_pos (-l)]
    have h2 : -(l⁻¹ * Real.exp (-(l * (1 - 0)))) - -(l⁻¹ * Real.exp (-(l * (1 - Real.exp (-2 * 0))))) =
        (1 - Real.exp (-l)) / l := by
      simp; field_simp; ring
    rw [h2, div_le_div_iff₀ hl0 (by linarith)]
    nlinarith

/-- **Lemma 8.4**, last assertion. -/
theorem gauss_interp (μ : Measure X) (f : X → ℝ) (a b : ℝ) (hf : MemLp f 2 μ)
    (h1 : eLpNorm f 1 μ ≤ ENNReal.ofReal b) (h2 : eLpNorm f 2 μ ≤ ENNReal.ofReal a) (hb : 0 < b) (hba : b ≤ a) :
    2 * ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-2 * u)) * eLpNorm f (ENNReal.ofReal (1 + Real.exp (-2 * u))) μ ^ 2 ≤
      ENNReal.ofReal (2 * a ^ 2 / (1 + Real.log (a / b))) := by
  have hl : 0 ≤ Real.log (a / b) := Real.log_nonneg ((one_le_div hb).2 hba)
  have hm : Measurable fun u : ℝ =>
      ENNReal.ofReal (2 * Real.exp (-2 * u) * Real.exp (-(Real.log (a / b) * (1 - Real.exp (-2 * u))))) := by fun_prop
  calc 2 * ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-2 * u)) * eLpNorm f (ENNReal.ofReal (1 + Real.exp (-2 * u))) μ ^ 2
      ≤ 2 * ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-2 * u)) *
          ENNReal.ofReal (a ^ 2 * Real.exp (-(Real.log (a / b) * (1 - Real.exp (-2 * u))))) := by
        refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioi fun u hu => mul_le_mul' le_rfl ?_)
        have hu' : 0 < u := hu
        exact eLpNorm_sq_interp μ hf.1 h1 h2 hb hba (Real.exp_pos _) (Real.exp_le_one_iff.2 (by linarith))
    _ = ENNReal.ofReal (a ^ 2) * ∫⁻ u in Ioi (0 : ℝ),
          ENNReal.ofReal (2 * Real.exp (-2 * u) * Real.exp (-(Real.log (a / b) * (1 - Real.exp (-2 * u))))) := by
        rw [← lintegral_const_mul _ hm, ← lintegral_const_mul _ (by fun_prop)]
        refine lintegral_congr fun u => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (sq_nonneg _),
          show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (a ^ 2) * ENNReal.ofReal (2 / (1 + Real.log (a / b))) :=
        mul_le_mul' le_rfl (lintegral_exp_interp hl)
    _ = _ := by
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; ring

end NonposCharge.Proofs
