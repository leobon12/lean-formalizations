import AlmostSureLFPP.FatMain
import AlmostSureLFPP.SkelC3
import PositiveQMetric.Field.Spectral

/-!
# Step C5 (`Lwc`), part 1: the increments of a convolution in Fourier form

`incV s z = ∫ 2(1 - cos 2π⟨z,ζ⟩) s(ζ) dζ` is the variance of the increment over `z` of a field with the spectral density `s`; `s` may have a singularity at the origin.
For the whole plane field `E (h∗ϱ_ε(x) - h∗ϱ_ε(y))² = incV s ((x-y)/δ)`, `ε = δr`, `s(ζ) = c|ζ|^{-d} ϱ̂(rζ)²` (`var_mollify`), with the constant `c` of the log-covariance.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set PositiveQMetric AlmostSureLFPP.Skel
open HigherDimLQGMetric (IsNormalizedLGF TestRd0 logCovRd)
open scoped FourierTransform

namespace AlmostSureLFPP.Lwc
variable {d : ℕ}

/-- `2(1 - cos 2π⟨z,ζ⟩)` -/
def osc (z ζ : Space d) : ℝ := 2 * (1 - Real.cos (2 * Real.pi * inner ℝ z ζ))

theorem osc_nonneg (z ζ : Space d) : 0 ≤ osc z ζ := by have := Real.cos_le_one (2 * Real.pi * inner ℝ z ζ); unfold osc; linarith
theorem osc_le (z ζ : Space d) : osc z ζ ≤ 4 := by have := Real.neg_one_le_cos (2 * Real.pi * inner ℝ z ζ); unfold osc; linarith
theorem continuous_osc (z : Space d) : Continuous (osc z) := by unfold osc; fun_prop
theorem osc_smul (r : ℝ) (z ζ : Space d) : osc (r • z) ζ = osc z (r • ζ) := by simp only [osc, inner_smul_left, inner_smul_right]; rfl

/-- the variance of the increment over `z` for the spectral density `s` -/
def incV (s : Space d → ℝ) (z : Space d) : ℝ := ∫ ζ, osc z ζ * s ζ

/-- the constant of the log-covariance; it is the radial constant of every noise kernel -/
theorem exists_const (d : ℕ) (hd : 1 ≤ d) : ∃ c : ℝ, 0 < c ∧ (∀ φ : TestRd0 d, logCovRd φ.1 φ.1 = c * ∫ ζ : Space d, ‖ζ‖ ^ (-(d : ℝ)) * ‖𝓕 (fun x : Space d => (φ.1 x : ℂ)) ζ‖ ^ 2) ∧
    ∀ (h3 : 3 ≤ d) (K : NoiseKernel d), radialSpectralCoefficient ⟨d, h3⟩ K = c := by
  obtain ⟨c, hc, h⟩ := HigherDimLQGMetric.logCovRd_eq_fourier hd
  refine ⟨c, hc, h, fun h3 K => ?_⟩
  rw [radialSpectralCoefficient_eq_spectralVarianceConstant, eq_spectralVarianceConstant ⟨d, h3⟩ h]

/-- the transform of `ϱ_ε(x - ·)` -/
theorem fourier_mollifierTest (ϱ : Mollifier d) (ε : Scale) (x ζ : Space d) :
    𝓕 (fun y => (mollifierTest ϱ ε x y : ℂ)) ζ = Complex.exp (((-2 * Real.pi * inner ℝ x ζ : ℝ) : ℂ) * Complex.I) * (cosT ϱ.1 (ε.1 • ζ) : ℂ) := by
  have hε := ε.2
  have h1 : ∀ y : Space d, Complex.exp (↑(-2 * Real.pi * inner ℝ y ζ) * Complex.I) • (mollifierTest ϱ ε x y : ℂ) =
      (fun u : Space d => Complex.exp (((-2 * Real.pi * inner ℝ x ζ : ℝ) : ℂ) * Complex.I) * (((ε.1 ^ d)⁻¹ : ℝ) * (Complex.exp (↑(-2 * Real.pi * inner ℝ (-(ε.1⁻¹ • u)) (ε.1 • ζ)) * Complex.I) • (ϱ.1 (-(ε.1⁻¹ • u)) : ℂ)))) (x - y) := fun y => by
    simp only [mollifierTest_apply, smul_eq_mul, Fat.even]
    have : (-2 * Real.pi * inner ℝ y ζ : ℝ) = -2 * Real.pi * inner ℝ x ζ + -2 * Real.pi * inner ℝ (-(ε.1⁻¹ • (x - y))) (ε.1 • ζ) := by
      rw [inner_neg_left, inner_smul_left, inner_smul_right, inner_sub_left]
      simp only [conj_trivial]
      field_simp
      ring
    rw [this, Complex.ofReal_add, add_mul, Complex.exp_add]
    push_cast
    ring
  rw [Real.fourier_eq']
  simp_rw [h1]
  rw [integral_sub_left_eq_self (fun u : Space d => Complex.exp (((-2 * Real.pi * inner ℝ x ζ : ℝ) : ℂ) * Complex.I) * (((ε.1 ^ d)⁻¹ : ℝ) * (Complex.exp (↑(-2 * Real.pi * inner ℝ (-(ε.1⁻¹ • u)) (ε.1 • ζ)) * Complex.I) • (ϱ.1 (-(ε.1⁻¹ • u)) : ℂ)))) volume x,
    integral_const_mul, integral_const_mul, Measure.integral_comp_smul_of_nonneg volume (fun u : Space d => Complex.exp (↑(-2 * Real.pi * inner ℝ (-u) (ε.1 • ζ)) * Complex.I) • (ϱ.1 (-u) : ℂ)) ε.1⁻¹ (hR := inv_nonneg.2 hε.le),
    integral_neg_eq_self (fun u : Space d => Complex.exp (↑(-2 * Real.pi * inner ℝ u (ε.1 • ζ)) * Complex.I) • (ϱ.1 u : ℂ)), ← Real.fourier_eq', Fat.fourier_eq (Fat.integrable ϱ) (Fat.even ϱ)]
  congr 1
  simp only [finrank_euclideanSpace, Fintype.card_fin, inv_pow, inv_inv]
  rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (pow_ne_zero _ hε.ne'), Complex.ofReal_one, one_mul]

/-- the difference of two kernels: mean zero -/
def dif (ϱ : Mollifier d) (ε : Scale) (x y : Space d) : TestRd0 d :=
  ⟨mollifierTest ϱ ε x - mollifierTest ϱ ε y, by rw [integral_test_sub, integral_mollifierTest, integral_mollifierTest, sub_self]⟩

theorem norm_exp_sub_sq (a b : ℝ) : ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ^ 2 = 2 * (1 - Real.cos (a - b)) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Real.cos_sub]
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]

theorem norm_fourier_dif (ϱ : Mollifier d) (ε : Scale) (x y ζ : Space d) :
    ‖𝓕 (fun u => ((dif ϱ ε x y).1 u : ℂ)) ζ‖ ^ 2 = osc (x - y) ζ * cosT ϱ.1 (ε.1 • ζ) ^ 2 := by
  have h := testFourier_sub (mollifierTest ϱ ε x) (mollifierTest ϱ ε y) ζ
  unfold testFourier at h
  change ‖𝓕 (fun u => ((mollifierTest ϱ ε x - mollifierTest ϱ ε y : Test d) u : ℂ)) ζ‖ ^ 2 = _
  rw [h, fourier_mollifierTest, fourier_mollifierTest, ← sub_mul, norm_mul, mul_pow, norm_exp_sub_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs, osc, inner_sub_left]
  rw [show -2 * Real.pi * inner ℝ x ζ - -2 * Real.pi * inner ℝ y ζ = -(2 * Real.pi * (inner ℝ x ζ - inner ℝ y ζ)) by ring, Real.cos_neg]

/-- the spectral density of the convolution, at the scale one -/
def mY (c : ℝ) (ϱ : Mollifier d) (r : ℝ) (ζ : Space d) : ℝ := c * (‖ζ‖ ^ (-(d : ℝ)) * cosT ϱ.1 (r • ζ) ^ 2)

theorem mY_nonneg {c : ℝ} (hc : 0 ≤ c) (ϱ : Mollifier d) (r : ℝ) (ζ : Space d) : 0 ≤ mY c ϱ r ζ :=
  mul_nonneg hc (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))

/-- the change of variables `ζ = η/δ` -/
theorem scale_out (c : ℝ) (ϱ : Mollifier d) {δ : ℝ} (hδ : 0 < δ) (r : ℝ) (z η : Space d) :
    osc (δ⁻¹ • z) η * mY c ϱ r η = (δ ^ d)⁻¹ * (fun ζ : Space d => osc z ζ * mY c ϱ (δ * r) ζ) (δ⁻¹ • η) := by
  simp only [mY, osc_smul, smul_smul, norm_smul, norm_inv, Real.norm_of_nonneg hδ.le]
  rw [show δ * r * δ⁻¹ = r by field_simp, Real.mul_rpow (inv_nonneg.2 hδ.le) (norm_nonneg _), Real.inv_rpow hδ.le, Real.rpow_neg hδ.le, inv_inv, Real.rpow_natCast]
  have := pow_ne_zero d hδ.ne'
  field_simp

theorem integrable_osc_mY (hd : 1 ≤ d) (c : ℝ) (ϱ : Mollifier d) {r : ℝ} (hr : 0 < r) (z : Space d) : Integrable fun ζ => osc z ζ * mY c ϱ r ζ := by
  have h := (HigherDimLQGMetric.integrable_test_fourier_weight hd (dif ϱ ⟨r, hr⟩ z 0)).const_mul c
  refine h.congr (ae_of_all _ fun ζ => ?_)
  change c * (‖ζ‖ ^ (-(d : ℝ)) * ‖𝓕 (fun u => ((dif ϱ ⟨r, hr⟩ z 0).1 u : ℂ)) ζ‖ ^ 2) = _
  rw [norm_fourier_dif, sub_zero]; simp only [mY]; ring

theorem incV_scale (c : ℝ) (ϱ : Mollifier d) {δ : ℝ} (hδ : 0 < δ) (r : ℝ) (z : Space d) : incV (mY c ϱ r) (δ⁻¹ • z) = incV (mY c ϱ (δ * r)) z := by
  unfold incV
  simp_rw [scale_out c ϱ hδ r z]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume (fun ζ : Space d => osc z ζ * mY c ϱ (δ * r) ζ) δ⁻¹ (hR := inv_nonneg.2 hδ.le)]
  simp only [finrank_euclideanSpace, Fintype.card_fin, inv_pow, inv_inv, smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hδ.ne'), one_mul]

/-- **the increments of the convolution** -/
theorem var_mollify {c : ℝ} (hc : ∀ φ : TestRd0 d, logCovRd φ.1 φ.1 = c * ∫ ζ : Space d, ‖ζ‖ ^ (-(d : ℝ)) * ‖𝓕 (fun x : Space d => (φ.1 x : ℂ)) ζ‖ ^ 2)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution d} (hh : IsNormalizedLGF h P) (ϱ : Mollifier d) {ε : Scale} {δ r : ℝ} (hδ : 0 < δ) (hε : ε.1 = δ * r) (x y : Space d) :
    ∫ ω, (mollifiedField ϱ ε (h ω) x - mollifiedField ϱ ε (h ω) y) ^ 2 ∂P = incV (mY c ϱ r) (δ⁻¹ • (x - y)) := by
  rw [incV_scale c ϱ hδ, ← hε]
  have hm : Measurable fun ω => h ω (dif ϱ ε x y).1 := (HigherDimLQGMetric.measurable_distOn_apply _).comp hh.1.measurable
  have hv := hh.1.covariance_eq (dif ϱ ε x y) (dif ϱ ε x y)
  have hG := hh.1.gaussian.hasGaussianLaw_eval (dif ϱ ε x y)
  have h0 := hh.1.centered (dif ϱ ε x y)
  have e : ∀ ω, mollifiedField ϱ ε (h ω) x - mollifiedField ϱ ε (h ω) y = h ω (dif ϱ ε x y).1 := fun ω => (map_sub (h ω) _ _).symm
  simp only [e]
  rw [covariance_eq_sub hG.memLp_two hG.memLp_two] at hv
  have hv' : ∫ ω, h ω (dif ϱ ε x y).1 ^ 2 ∂P = logCovRd (dif ϱ ε x y).1 (dif ϱ ε x y).1 := by
    rw [← hv]
    simp only [h0, mul_zero, sub_zero, Pi.mul_apply, sq]
  rw [hv', hc, incV, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  change c * (‖ζ‖ ^ (-(d : ℝ)) * ‖𝓕 (fun u => ((dif ϱ ε x y).1 u : ℂ)) ζ‖ ^ 2) = _
  rw [norm_fourier_dif]; simp only [mY]; ring

end AlmostSureLFPP.Lwc
