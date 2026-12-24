import SubcriticalLimit.MxDef
import NonposCharge.Proofs.S02PinTail

/-! # Section 2: `H_t` as a white-noise integral, covariances, one-dimensional Gaussian bounds -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP (bandVec)
open scoped ENNReal NNReal RealInnerProductSpace

namespace SubcriticalLimit.Mx

variable {d : ℕ}

theorem two_rpow_div_log (t : ℝ) : (2 : ℝ) ^ (-(t / Real.log 2)) = Real.exp (-t) := by
  rw [Real.rpow_def_of_pos two_pos]
  congr 1
  have : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp

/-- the kernel vector of `H_t(x)` -/
def hvec (K : NoiseKernel d) (t : ℝ) (x : Space d) : WhiteNoiseIndex d := bandVec K.1 (Real.exp (-t)) 1 x

theorem exp_neg_le_one {t : ℝ} (ht : 0 ≤ t) : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 ht)

theorem inner_hvec (K : NoiseKernel d) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x y : Space d) :
    ⟪hvec K s x, hvec K t y⟫ = covInt K (x - y) (Real.exp (-s)) 1 := by
  rw [hvec, hvec, HigherDimLFPP.inner_bandVec K.2 (Real.exp_pos _) (Real.exp_pos _), max_eq_left (Real.exp_le_exp.2 (neg_le_neg hst)), min_self,
    covInt, intervalIntegral.integral_of_le (exp_neg_le_one hs), integral_Ioc_eq_integral_Ioo]

theorem inner_hvec' (K : NoiseKernel d) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x y : Space d) :
    ⟪hvec K t x, hvec K s y⟫ = covInt K (x - y) (Real.exp (-s)) 1 := by
  rw [hvec, hvec, HigherDimLFPP.inner_bandVec K.2 (Real.exp_pos _) (Real.exp_pos _), max_eq_right (Real.exp_le_exp.2 (neg_le_neg hst)), min_self,
    covInt, intervalIntegral.integral_of_le (exp_neg_le_one hs), integral_Ioc_eq_integral_Ioo]

theorem covInt_zero (K : NoiseKernel d) {s : ℝ} (hs : 0 ≤ s) : covInt K 0 (Real.exp (-s)) 1 = s := by
  have h := covInt_eq_inner K (0 : Space d) 0 (Real.exp_pos (-s)) (exp_neg_le_one hs)
  rw [sub_zero, real_inner_self_eq_norm_sq, HigherDimLFPP.norm_bandVec_sq K.2 (Real.exp_pos _) (exp_neg_le_one hs)] at h
  rw [h, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]

theorem inner_hvec_self (K : NoiseKernel d) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : Space d) :
    ⟪hvec K s x, hvec K t x⟫ = min s t := by
  rcases le_total s t with h | h
  · rw [inner_hvec K hs h, sub_self, covInt_zero K hs, min_eq_left h]
  · rw [inner_hvec' K ht h, sub_self, covInt_zero K ht, min_eq_right h]

theorem norm_hvec_sq (K : NoiseKernel d) {t : ℝ} (ht : 0 ≤ t) (x : Space d) : ‖hvec K t x‖ ^ 2 = t := by
  rw [← real_inner_self_eq_norm_sq, inner_hvec_self K ht ht, min_self]

/-- increments in `t` are orthogonal to the past -/
theorem inner_hvec_incr (K : NoiseKernel d) {s t t' : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ t') (x y : Space d) :
    ⟪hvec K s x, hvec K t' y - hvec K t y⟫ = 0 := by
  rw [inner_sub_right, inner_hvec K hs hst, inner_hvec K hs (hst.trans ht), sub_self]

/-- `0 ≤ t - Cov(H_t(w), H_t(z)) ≤ L |w - z|² e^{2t}` -/
theorem exists_covInt_close (K : NoiseKernel d) : ∃ L : ℝ, 0 < L ∧ (∀ v : Space d, ∀ t : ℝ, 0 ≤ t → |covInt K v (Real.exp (-t)) 1 - t| ≤ L * ‖v‖ ^ 2 * Real.exp t ^ 2) ∧
    ∀ (x y : Space d) (t : ℝ), 0 ≤ t → ‖hvec K t x - hvec K t y‖ ≤ L * ‖x - y‖ * Real.exp t := by
  obtain ⟨C, hC0, hC⟩ := kernelCovariance_quadraticBound K
  have hC2 : ∀ w, 1 - kernelCovariance K w ≤ C * ‖w‖ ^ 2 := fun w => (hC w).2
  refine ⟨C + 1, by linarith, fun v t ht => ?_, fun x y t ht => ?_⟩
  · have h1 := log_sub_covInt_le K hC0 hC2 v 0 (Real.exp_pos (-t)) (exp_neg_le_one ht)
    have h2 := covInt_le K v (Real.exp_pos (-t)) (exp_neg_le_one ht)
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp] at h1 h2
    rw [sub_zero] at h1
    have e : (Real.exp (-t) ^ 2)⁻¹ = Real.exp t ^ 2 := by rw [Real.exp_neg, inv_pow, inv_inv]
    rw [div_eq_mul_inv (C * ‖v‖ ^ 2), e] at h1
    have h3 : 0 ≤ ‖v‖ ^ 2 * Real.exp t ^ 2 := by positivity
    have h4 := mul_nonneg hC0 h3
    rw [abs_le]; constructor <;> nlinarith
  · have h1 := HigherDimLFPP.norm_bandVec_sub_sq_le K.2 hC0 hC2 (Real.exp_pos (-t)) 1 x y
    have e : (Real.exp (-t) ^ 2)⁻¹ = Real.exp t ^ 2 := by rw [Real.exp_neg, inv_pow, inv_inv]
    rw [div_eq_mul_inv, e] at h1
    refine le_of_sq_le_sq ?_ (by positivity)
    refine h1.trans ?_
    rw [mul_pow, mul_pow]
    have : C ≤ (C + 1) ^ 2 := by nlinarith
    gcongr

theorem covInt_exp (K : NoiseKernel d) (v : Space d) {s : ℝ} (hs : 0 ≤ s) :
    covInt K v (Real.exp (-s)) 1 = ∫ u in (0 : ℝ)..s, kernelCovariance K (Real.exp u • v) := by
  have h := intervalIntegral.integral_comp_mul_deriv'' (a := -s) (b := 0) (f := Real.exp) (f' := Real.exp)
    (g := fun u => kernelCovariance K (u⁻¹ • v) / u) Real.continuous_exp.continuousOn (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.continuous_exp.continuousOn (by
      have h1 := HigherDimLFPP.continuousOn_autoCorr_div K.2 (Real.exp_pos (-s)) 1 v
      refine h1.mono ?_
      rintro _ ⟨u, hu, rfl⟩
      rw [uIcc_of_le (neg_nonpos.2 hs)] at hu
      exact ⟨Real.exp_le_exp.2 hu.1, Real.exp_le_one_iff.2 hu.2⟩)
  rw [Real.exp_zero] at h
  rw [covInt, ← h, ← neg_zero, ← intervalIntegral.integral_comp_neg]
  · simp only [neg_zero]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [Function.comp, ← Real.exp_neg, neg_neg]
    rw [div_mul_cancel₀ _ (Real.exp_pos _).ne']

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

section Field
variable [NeZero d] {K : NoiseKernel d}

theorem Ht_isBandVersion (S : Setup K P) {t : ℝ} (ht : 0 ≤ t) : HigherDimLFPP.IsBandVersion P S.W K.1 (Real.exp (-t)) 1 (Ht S t) := by
  have h := S.band_le (s := 0) (t := t / Real.log 2) (div_nonneg ht (Real.log_nonneg one_le_two))
  rw [two_rpow_div_log, neg_zero, Real.rpow_zero] at h
  exact h

theorem Ht_ae (S : Setup K P) {t : ℝ} (ht : 0 ≤ t) (x : Space d) : Ht S t x =ᵐ[P] S.W (hvec K t x) := (Ht_isBandVersion S ht).ae_eq x

theorem continuous_Ht (S : Setup K P) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) : Continuous fun x => Ht S t x ω := (Ht_isBandVersion S ht).continuous ω

theorem measurable_Ht (S : Setup K P) {t : ℝ} (ht : 0 ≤ t) (x : Space d) : Measurable (Ht S t x) := (Ht_isBandVersion S ht).measurable x

theorem Ht_zero (S : Setup K P) (x : Space d) (ω : Ω) : Ht S 0 x ω = 0 := by rw [Ht, zero_div, S.band_self]

/-- **(2.2)** -/
theorem cov_Ht (S : Setup K P) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : Space d) :
    cov[Ht S s x, Ht S t y; P] = ∫ u in (0 : ℝ)..min s t, kernelCovariance K (Real.exp u • (x - y)) := by
  rw [HigherDimLFPP.covariance_congr_ae (Ht_ae S hs x) (Ht_ae S ht y), S.whiteNoise.cov_eq]
  rcases le_total s t with h | h
  · rw [inner_hvec K hs h, min_eq_left h, covInt_exp K _ hs]
  · rw [inner_hvec' K ht h, min_eq_right h, covInt_exp K _ ht]

/-- `H_t(x)` has variance `t`. -/
theorem hasLaw_Ht (S : Setup K P) {t : ℝ} (ht : 0 ≤ t) (x : Space d) : HasLaw (Ht S t x) (gaussianReal 0 t.toNNReal) P := by
  have h := (S.whiteNoise.hasLaw_single (hvec K t x)).congr (Ht_ae S ht x)
  rwa [norm_hvec_sq K ht] at h

end Field

/-! ### One-dimensional Gaussian bounds -/

theorem gauss_Icc_le {v : ℝ} (hv : 0 < v) {a b D : ℝ} (hab : a ≤ b) (hD : ∀ x ∈ Icc a b, Real.exp (-x ^ 2 / (2 * v)) ≤ D) :
    gaussianReal 0 v.toNNReal (Icc a b) ≤ ENNReal.ofReal ((b - a) / √v * D) := by
  have hv0 : v.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hv).ne'
  rw [gaussianReal_apply 0 hv0]
  have h1 : ∀ x ∈ Icc a b, gaussianPDF 0 v.toNNReal x ≤ ENNReal.ofReal (1 / √v * D) := fun x hx => by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal, Real.coe_toNNReal _ hv.le, sub_zero]
    refine mul_le_mul ?_ (hD x hx) (Real.exp_pos _).le (by positivity)
    rw [← one_div]
    refine one_div_le_one_div_of_le (Real.sqrt_pos.2 hv) (Real.sqrt_le_sqrt ?_)
    nlinarith [Real.pi_gt_three]
  refine (setLIntegral_mono measurable_const h1).trans ?_
  have hD0 : 0 ≤ D := (Real.exp_pos _).le.trans (hD a (left_mem_Icc.2 hab))
  rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

theorem gauss_Icc_le' {v : ℝ} (hv : 0 < v) {a b : ℝ} (hab : a ≤ b) : gaussianReal 0 v.toNNReal (Icc a b) ≤ ENNReal.ofReal ((b - a) / √v) := by
  have := gauss_Icc_le hv hab (D := 1) fun x _ => Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg x)) (by positivity))
  rwa [mul_one] at this

/-- lower bound at the origin -/
theorem gauss_Icc_ge {v : ℝ} (hv : 1 ≤ v) : ENNReal.ofReal (1 / (4 * √v)) ≤ gaussianReal 0 v.toNNReal (Icc (-1) 1) := by
  have hv' : 0 < v := one_pos.trans_le hv
  have hv0 : v.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hv').ne'
  rw [gaussianReal_apply 0 hv0]
  have h1 : ∀ x ∈ Icc (-1 : ℝ) 1, ENNReal.ofReal (1 / (8 * √v)) ≤ gaussianPDF 0 v.toNNReal x := fun x hx => by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal, Real.coe_toNNReal _ hv'.le, sub_zero]
    have e1 : 1 / 2 ≤ Real.exp (-x ^ 2 / (2 * v)) := by
      have h2 : -x ^ 2 / (2 * v) ≥ -(1 / 2) := by
        rw [ge_iff_le, le_div_iff₀ (by positivity)]
        nlinarith [hx.1, hx.2, mul_nonneg (by linarith [hx.1] : 0 ≤ x + 1) (by linarith [hx.2] : 0 ≤ 1 - x)]
      have := Real.add_one_le_exp (-x ^ 2 / (2 * v)); linarith
    have e2 : 1 / (4 * √v) ≤ (√(2 * Real.pi * v))⁻¹ := by
      rw [← one_div]
      refine one_div_le_one_div_of_le (Real.sqrt_pos.2 (by positivity)) ?_
      rw [show (4 : ℝ) * √v = √(16 * v) by rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_lt_four])
    calc 1 / (8 * √v) = 1 / (4 * √v) * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul e2 e1 (by norm_num) (by positivity)
  calc ENNReal.ofReal (1 / (4 * √v)) = ∫⁻ _ in Icc (-1 : ℝ) 1, ENNReal.ofReal (1 / (8 * √v)) := by
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    _ ≤ _ := setLIntegral_mono (measurable_gaussianPDF _ _) h1

end SubcriticalLimit.Mx
