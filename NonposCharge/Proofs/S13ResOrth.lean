import NonposCharge.Proofs.S13ResSpec

/-!
# Orthogonality of `h_t - Ψ_t * h` and `h` (for Lemma 13.1)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set FourierTransform
open PositiveQMetric HigherDimLQGMetric
open scoped RealInnerProductSpace ComplexConjugate NNReal

namespace NonposCharge.Proofs.S13Res

variable {d : ℕ} [NeZero d] (K : NoiseKernel d)

/-- `Z(ξ) = κ_K |2πξ|^{-d}`. -/
def zx (ξ : Space d) : ℝ := kapK K * (‖(2 * Real.pi) • ξ‖ ^ d)⁻¹

omit [NeZero d] in
theorem zx_nonneg (ξ : Space d) : 0 ≤ zx K ξ := mul_nonneg (kapK_nonneg K) (by positivity)

theorem kh_sq {u : ℝ} (hu : 0 < u) (ξ : Space d) : kh K (u, ξ) ^ 2 = u ^ (d - 1) * cosHat K.1 (u • ((2 * Real.pi) • ξ)) ^ 2 := by
  rw [kh, ite_eq_left hu, mul_pow, ← Real.rpow_natCast (u ^ _), ← Real.rpow_mul hu.le, ← Real.rpow_natCast u (d - 1),
    Nat.cast_sub NeZero.one_le]
  congr 2; push_cast; ring

omit [NeZero d] in
theorem kh_of_nonpos {u : ℝ} (hu : ¬ 0 < u) (ξ : Space d) : kh K (u, ξ) = 0 := by simp [kh, hu]

omit [NeZero d] in
theorem two_pi_smul_ne {ξ : Space d} (hξ : ξ ≠ 0) : (2 * Real.pi) • ξ ≠ 0 := smul_ne_zero (by positivity) hξ

theorem kh_sq_indicator (ξ : Space d) : (fun u => kh K (u, ξ) ^ 2) = (Ioi (0 : ℝ)).indicator fun u => u ^ (d - 1) * cosHat K.1 (u • ((2 * Real.pi) • ξ)) ^ 2 := by
  funext u
  by_cases hu : 0 < u
  · rw [kh_sq K hu, indicator_of_mem (mem_Ioi.2 hu)]
  · rw [kh_of_nonpos K hu, indicator_of_notMem (by simpa using hu)]; norm_num

theorem integrable_kh_sq {ξ : Space d} (hξ : ξ ≠ 0) : Integrable fun u => kh K (u, ξ) ^ 2 := by
  rw [kh_sq_indicator, integrable_indicator_iff measurableSet_Ioi]
  exact integrableOn_scale K (two_pi_smul_ne hξ)

theorem setIntegral_kh_sq {ξ : Space d} (hξ : ξ ≠ 0) (t : ℝ) : ∫ u in Ioi ((2 : ℝ) ^ (-t)), kh K (u, ξ) ^ 2 = zx K ξ * mt K t ξ := by
  have h : (0 : ℝ) < (2 : ℝ) ^ (-t) := Real.rpow_pos_of_pos (by norm_num) _
  rw [zx, mt, ← integral_scale K (two_pi_smul_ne hξ) h.le]
  exact setIntegral_congr_fun measurableSet_Ioi fun u hu => kh_sq K (h.trans hu) ξ

theorem integral_kh_sq {ξ : Space d} (hξ : ξ ≠ 0) : ∫ u, kh K (u, ξ) ^ 2 = zx K ξ := by
  have h := integral_scale K (two_pi_smul_ne hξ) le_rfl
  rw [zero_mul, residHat_zero, mul_one] at h
  rw [kh_sq_indicator, integral_indicator measurableSet_Ioi, h, zx]

omit [NeZero d] in
theorem mt_nonneg (t : ℝ) (ξ : Space d) : 0 ≤ mt K t ξ := residHat_nonneg K (by positivity)
theorem mt_le_one (t : ℝ) (ξ : Space d) : mt K t ξ ≤ 1 := residHat_le_one K (by positivity)

theorem mt_mono {s t : ℝ} (h : s ≤ t) (ξ : Space d) : mt K s ξ ≤ mt K t ξ :=
  residHat_anti K (by positivity) (by gcongr; norm_num)

/-- `1_{u > 2^{-t}} - m_t(ξ)`. -/
def dt (t : ℝ) (p : ℝ × Space d) : ℝ := (if (2 : ℝ) ^ (-t) < p.1 then 1 else 0) - mt K t p.2

omit [NeZero d] in
theorem dt_mul_kh (t : ℝ) (ξ : Space d) : (fun u => dt K t (u, ξ) * kh K (u, ξ) ^ 2) =
    fun u => (Ioi ((2 : ℝ) ^ (-t))).indicator (fun u => kh K (u, ξ) ^ 2) u - mt K t ξ * kh K (u, ξ) ^ 2 := by
  funext u
  simp only [dt, indicator_apply, mem_Ioi]
  split_ifs <;> ring

theorem integrable_dt {ξ : Space d} (hξ : ξ ≠ 0) (t : ℝ) : Integrable fun u => dt K t (u, ξ) * kh K (u, ξ) ^ 2 := by
  rw [dt_mul_kh]
  exact ((integrable_kh_sq K hξ).indicator measurableSet_Ioi).sub ((integrable_kh_sq K hξ).const_mul _)

theorem integral_dt {ξ : Space d} (hξ : ξ ≠ 0) (t : ℝ) : ∫ u, dt K t (u, ξ) * kh K (u, ξ) ^ 2 = 0 := by
  rw [dt_mul_kh, integral_sub ((integrable_kh_sq K hξ).indicator measurableSet_Ioi) ((integrable_kh_sq K hξ).const_mul _),
    integral_indicator measurableSet_Ioi, setIntegral_kh_sq K hξ, integral_const_mul, integral_kh_sq K hξ]
  ring

theorem ae_ne_zero : ∀ᵐ ξ : Space d, ξ ≠ 0 := by
  have : Nontrivial (Space d) := ⟨⟨HigherDimLFPP.e₁ d, 0, fun h => by have := norm_e₁ (d := d); rw [h, norm_zero] at this; exact zero_ne_one this⟩⟩
  exact compl_mem_ae_iff.2 (measure_singleton (0 : Space d))

variable {K} (Ψ : ResidKernel K)

theorem inner_evec_test (t : ℝ≥0) (x : Space d) (φ : ZeroMeanTest d) : ⟪evec Ψ t x, testNoiseVector K φ⟫ = 0 := by
  have h1 := isSpec_evec Ψ t x
  have h2 := isSpec_test K φ
  rw [h1.inner_eq h2, integral_prod_symm _ (h1.integrable h2)]
  rw [integral_eq_zero_of_ae, Complex.zero_re]
  filter_upwards [ae_ne_zero (d := d)] with ξ hξ
  have h3 : ∀ u : ℝ, (((if (2 : ℝ) ^ (-(t : ℝ)) < u then 1 else 0) - mt K t ξ : ℝ) : ℂ) * ex x ξ * (kh K (u, ξ) : ℂ) *
      conj (𝓕 (fun z => (φ.1 z : ℂ)) ξ * (kh K (u, ξ) : ℂ)) = (ex x ξ * conj (𝓕 (fun z => (φ.1 z : ℂ)) ξ)) * ((dt K t (u, ξ) * kh K (u, ξ) ^ 2 : ℝ) : ℂ) := by
    intro u
    rw [map_mul, Complex.conj_ofReal, dt]
    push_cast; ring
  simp only [h3]
  rw [integral_const_mul, integral_complex_ofReal, integral_dt K hξ, Complex.ofReal_zero, mul_zero, Pi.zero_apply]

theorem integrable_zx_mt (Ψ : ResidKernel K) (t : ℝ≥0) : Integrable fun ξ : Space d => zx K ξ * mt K t ξ * (1 - mt K t ξ) := by
  have h1 := isSpec_evec Ψ t 0
  have h2 := (h1.integrable h1).re.integral_prod_right
  refine h2.congr ?_
  filter_upwards [ae_ne_zero (d := d)] with ξ hξ
  have h3 : ∀ u : ℝ, RCLike.re ((((if (2 : ℝ) ^ (-(t : ℝ)) < u then 1 else 0) - mt K t ξ : ℝ) : ℂ) * ex 0 ξ * (kh K (u, ξ) : ℂ) *
      conj ((((if (2 : ℝ) ^ (-(t : ℝ)) < u then 1 else 0) - mt K t ξ : ℝ) : ℂ) * ex 0 ξ * (kh K (u, ξ) : ℂ))) =
      (1 - mt K t ξ) * (Ioi ((2 : ℝ) ^ (-(t : ℝ)))).indicator (fun u => kh K (u, ξ) ^ 2) u - mt K t ξ * (dt K t (u, ξ) * kh K (u, ξ) ^ 2) := by
    intro u
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, norm_mul, norm_ex, mul_one, Complex.norm_real, Complex.norm_real]
    rw [RCLike.re_to_complex, Complex.ofReal_re, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    simp only [dt, indicator_apply, mem_Ioi]
    split_ifs <;> ring
  simp only [h3]
  have i1 : Integrable fun u => (Ioi ((2 : ℝ) ^ (-(t : ℝ)))).indicator (fun u => kh K (u, ξ) ^ 2) u := (integrable_kh_sq K hξ).indicator measurableSet_Ioi
  rw [integral_sub (i1.const_mul _) ((integrable_dt K hξ t).const_mul _), integral_const_mul, integral_const_mul, integral_dt K hξ, integral_indicator measurableSet_Ioi,
    setIntegral_kh_sq K hξ]
  ring

theorem tendsto_mt (ξ : Space d) : Tendsto (fun t : ℝ => mt K t ξ) atTop (𝓝 1) := by
  have h1 : Tendsto (fun t : ℝ => (2 : ℝ) ^ (-t) * ‖(2 * Real.pi) • ξ‖) atTop (𝓝 0) := by
    have h2 := ((tendsto_rpow_atTop_of_base_lt_one (2⁻¹ : ℝ) (by norm_num) (by norm_num))).mul_const ‖(2 * Real.pi) • ξ‖
    rw [zero_mul] at h2
    exact h2.congr fun t => by rw [Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
  have := ((continuous_residHat K).tendsto 0).comp h1
  rwa [residHat_zero] at this

end NonposCharge.Proofs.S13Res
