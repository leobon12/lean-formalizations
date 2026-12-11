import PositiveQMetric.Field.WholeSpace
import HigherDimLFPP.Paths.DistOn
import HigherDimLQGMetric.Field.Affine
import HigherDimLQGMetric.LGF.BoxField

/-!
# The literal spectral coefficient in Lemma 2.2

The Fourier transform is `exp (-2πi⟨x,ζ⟩)`, as in the pinned library. All analytic
inputs are reused from `HigherDimLQGMetric.LogEnergy.Fourier`, including its proved
private helpers. The local macro spells their actual names (whose private prefix
contains a numerical name component); it expands to ordinary library constants.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped FourierTransform

open Lean in
local macro "spectralLibrary%" n:ident : term =>
  pure (mkIdent (Name.str (Name.str
    (Name.num `_private.HigherDimLQGMetric.LogEnergy.Fourier 0)
    "HigherDimLQGMetric") n.getId.toString))

namespace PositiveQMetric

/-- The constant `κ_d = ∫₀∞ v^(d-1) |K̂(v e₁)|² dv` in Lemma 2.2. -/
def radialSpectralCoefficient (d : Dimension) (K : NoiseKernel d.1) : ℝ :=
  ∫ v in Ioi (0 : ℝ), v ^ ((d.1 : ℝ) - 1) *
    ‖𝓕 (fun x : Space d.1 => (K.1 x : ℂ)) (v • HigherDimLFPP.e₁ d.1)‖ ^ 2

/-- The Euclidean surface area of the unit sphere, with the unnormalized Haar
surface measure. This differs from the source's probability measure `σ`. -/
def unitSphereArea (d : Dimension) : ℝ :=
  (volume : Measure (Space d.1)).toSphere.real univ

theorem unitSphereArea_eq (d : Dimension) :
    unitSphereArea d = (d.1 : ℝ) * (volume : Measure (Space d.1)).real (Metric.ball 0 1) := by
  rw [unitSphereArea, Measure.toSphere_real_apply_univ, HigherDimLQGMetric.finrank_rd]

theorem unitSphereArea_pos (d : Dimension) : 0 < unitSphereArea d := by
  rw [unitSphereArea_eq]
  apply mul_pos (Nat.cast_pos.mpr (by have := d.2; omega))
  rw [Measure.real_def]
  exact ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).ne'
    (by finiteness)

/-- The literal radial integrand is integrable, so its real integral has no junk
value from a failed Bochner-integrability condition. -/
theorem radialSpectralCoefficient_integrable (d : Dimension) (K : NoiseKernel d.1) :
    IntegrableOn (fun v : ℝ => v ^ ((d.1 : ℝ) - 1) *
      ‖𝓕 (fun x : Space d.1 => (K.1 x : ℂ)) (v • HigherDimLFPP.e₁ d.1)‖ ^ 2)
      (Ioi 0) :=
  (spectralLibrary% kernel_radial_integrable) (by have := d.2; omega) K.2 _
    (HigherDimLFPP.norm_e₁ (by have := d.2; omega))

theorem radialSpectralCoefficient_pos (d : Dimension) (K : NoiseKernel d.1) :
    0 < radialSpectralCoefficient d K :=
  (spectralLibrary% kernel_radial_integral_pos) (by have := d.2; omega) K.2 _
    (HigherDimLFPP.norm_e₁ (by have := d.2; omega))

/-- Kernel independence is the existing arbitrary-kernel theorem verbatim. -/
theorem radialSpectralCoefficient_independent (d : Dimension) (K J : NoiseKernel d.1) :
    radialSpectralCoefficient d K = radialSpectralCoefficient d J :=
  HigherDimLQGMetric.kernel_radial_constant_independent (by have := d.2; omega) K.2 J.2 _
    (HigherDimLFPP.norm_e₁ (by have := d.2; omega))

/-- Polar coordinates and Plancherel identify the normalized kernel's radial mass.
This is the mass calculation already used inside the library's kernel-independence
proof, specialized to the paper's `e₁`. -/
theorem unitSphereArea_mul_radialSpectralCoefficient (d : Dimension)
    (K : NoiseKernel d.1) : unitSphereArea d * radialSpectralCoefficient d K = 1 := by
  have hd : 1 ≤ d.1 := by have := d.2; omega
  letI : NeZero d.1 := ⟨by omega⟩
  have he : ‖HigherDimLFPP.e₁ d.1‖ = 1 := HigherDimLFPP.norm_e₁ (by omega)
  have hrad (ζ : Space d.1) :
      ‖𝓕 (fun x : Space d.1 => (K.1 x : ℂ)) ζ‖ ^ 2 =
      ‖𝓕 (fun x : Space d.1 => (K.1 x : ℂ)) (‖ζ‖ • HigherDimLFPP.e₁ d.1)‖ ^ 2 := by
    have hn : ‖ζ‖ = ‖‖ζ‖ • HigherDimLFPP.e₁ d.1‖ := by simp [norm_smul, he]
    rw [(spectralLibrary% fourier_kernel_radial) K.2 hn]
  have hpolar := integral_fun_norm_addHaar (volume : Measure (Space d.1))
    (fun r : ℝ => ‖𝓕 (fun x : Space d.1 => (K.1 x : ℂ))
      (r • HigherDimLFPP.e₁ d.1)‖ ^ 2)
  simp only [smul_eq_mul, HigherDimLQGMetric.finrank_rd] at hpolar
  have hexp : (∫ s in Ioi (0 : ℝ), s ^ (d.1 - 1) *
      ‖𝓕 (fun x : Space d.1 => (K.1 x : ℂ)) (s • HigherDimLFPP.e₁ d.1)‖ ^ 2) =
      radialSpectralCoefficient d K := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    change s ^ (d.1 - 1) * _ = s ^ ((d.1 : ℝ) - 1) * _
    congr 1
    rw [← Real.rpow_natCast]
    congr 1
    norm_num [Nat.cast_sub hd]
  rw [hexp] at hpolar
  have hleft : (∫ ζ : Space d.1,
      ‖𝓕 (fun x : Space d.1 => (K.1 x : ℂ)) ζ‖ ^ 2) = 1 := by
    have hp := SchwartzMap.integral_norm_sq_fourier ((spectralLibrary% kernelComplexSchwartz) K.2)
    rw [SchwartzMap.fourier_coe] at hp
    have hco : ((spectralLibrary% kernelComplexSchwartz) K.2 : Space d.1 → ℂ) =
        fun x => (K.1 x : ℂ) := rfl
    rw [hco] at hp
    rw [hp]
    convert K.2.integral_sq using 1
    apply integral_congr_ae
    exact ae_of_all _ fun x => by simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [show (∫ ζ : Space d.1,
      ‖𝓕 (fun x : Space d.1 => (K.1 x : ℂ)) ζ‖ ^ 2) =
      ∫ ζ : Space d.1, ‖𝓕 (fun x : Space d.1 => (K.1 x : ℂ))
        (‖ζ‖ • HigherDimLFPP.e₁ d.1)‖ ^ 2 from
    integral_congr_ae (ae_of_all _ hrad), hpolar] at hleft
  rw [unitSphereArea_eq]
  simpa only [nsmul_eq_mul, smul_eq_mul, mul_assoc] using hleft

/-- The coefficient equals the reciprocal Euclidean unit-sphere area. -/
theorem radialSpectralCoefficient_eq_inv_unitSphereArea (d : Dimension)
    (K : NoiseKernel d.1) : radialSpectralCoefficient d K = (unitSphereArea d)⁻¹ := by
  rw [← one_div]
  apply (eq_div_iff (unitSphereArea_pos d).ne').2
  simpa only [mul_comm] using unitSphereArea_mul_radialSpectralCoefficient d K

/-- The logarithmic covariance's spectral formula with the literal arbitrary-`K`
coefficient, rather than an existentially chosen positive constant. -/
theorem logCov_eq_radialSpectralCoefficient (d : Dimension) (K : NoiseKernel d.1)
    (φ : Test d.1) (hφ : ∫ x, φ x = 0) :
    HigherDimLQGMetric.logCovRd φ φ = radialSpectralCoefficient d K *
      ∫ ζ : Space d.1, ‖ζ‖ ^ (-(d.1 : ℝ)) *
        ‖𝓕 (fun x : Space d.1 => (φ x : ℂ)) ζ‖ ^ 2 := by
  have hd : 1 ≤ d.1 := by have := d.2; omega
  letI : NeZero d.1 := ⟨by omega⟩
  rw [(spectralLibrary% logCovRd_eq_integral_swapped) hd ⟨φ, hφ⟩ K.2]
  calc
    _ = ∫ ζ : Space d.1, radialSpectralCoefficient d K *
        (‖ζ‖ ^ (-(d.1 : ℝ)) * ‖𝓕 (fun x : Space d.1 => (φ x : ℂ)) ζ‖ ^ 2) := by
      apply integral_congr_ae
      filter_upwards [Measure.ae_ne volume (0 : Space d.1)] with ζ hζ
      rw [integral_mul_const, (spectralLibrary% integral_kernel_scale) hd K.2 _
        (HigherDimLFPP.norm_e₁ (by omega)) ζ hζ]
      dsimp [radialSpectralCoefficient]
      ring
    _ = _ := integral_const_mul _ _

/-- Lemma 2.2 with its actual coefficient, for every realization of the pinned
whole-space field. -/
theorem normalizedField_spectral_variance (d : Dimension) (K : NoiseKernel d.1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Distribution d.1}
    (hh : HigherDimLQGMetric.IsNormalizedLGF h P) (φ : Test d.1) (hφ : ∫ x, φ x = 0) :
    Var[(fun ω => h ω φ); P] = radialSpectralCoefficient d K *
      ∫ ζ : Space d.1, ‖ζ‖ ^ (-(d.1 : ℝ)) *
        ‖𝓕 (fun x : Space d.1 => (φ x : ℂ)) ζ‖ ^ 2 := by
  have hm : Measurable (fun ω => h ω φ) :=
    (HigherDimLQGMetric.measurable_distOn_apply φ).comp hh.1.measurable
  rw [← covariance_self hm.aemeasurable]
  exact (hh.1.covariance_eq ⟨φ, hφ⟩ ⟨φ, hφ⟩).trans
    (logCov_eq_radialSpectralCoefficient d K φ hφ)

/-- The canonical-law version bridges the existing existential-constant formula. -/
theorem wholeSpace_spectral_variance_literal (d : Dimension) (K : NoiseKernel d.1)
    (φ : Test d.1) (hφ : ∫ x, φ x = 0) :
    Var[(fun h : Distribution d.1 => h φ); wholeSpaceLaw d] = radialSpectralCoefficient d K *
      ∫ ζ : Space d.1, ‖ζ‖ ^ (-(d.1 : ℝ)) *
        ‖𝓕 (fun x : Space d.1 => (φ x : ℂ)) ζ‖ ^ 2 :=
  normalizedField_spectral_variance d K (wholeSpaceLaw_characterization d).2.1 φ hφ

/-! ## The dimensional constant `κ_d`, polarization, and constant identification -/

/-- The constant `κ_d` of Lemma 2.2, under the canonical name of the vocabulary audit: the
reciprocal Euclidean area of the unit sphere. It depends only on the dimension. -/
def spectralVarianceConstant (d : Dimension) : ℝ := (unitSphereArea d)⁻¹

theorem spectralVarianceConstant_pos (d : Dimension) : 0 < spectralVarianceConstant d :=
  inv_pos.mpr (unitSphereArea_pos d)

/-- Every admissible kernel gives the same coefficient `κ_d`. -/
theorem radialSpectralCoefficient_eq_spectralVarianceConstant (d : Dimension)
    (K : NoiseKernel d.1) : radialSpectralCoefficient d K = spectralVarianceConstant d :=
  radialSpectralCoefficient_eq_inv_unitSphereArea d K

/-- The standard bump kernel is an admissible source kernel, so kernel-free statements below
have a witness. -/
def standardNoiseKernel (d : ℕ) : NoiseKernel d :=
  ⟨HigherDimLFPP.bumpKernel d, HigherDimLFPP.isLFPPKernel_bumpKernel d⟩

/-- The complex Fourier transform `φ̂(ζ) = ∫ e^{-2πi x·ζ} φ(x) dx` of a real test. -/
def testFourier {d : ℕ} (φ : Test d) (ζ : Space d) : ℂ :=
  𝓕 (fun x : Space d => (φ x : ℂ)) ζ

theorem integrable_test_complex {d : ℕ} (φ : Test d) :
    Integrable (fun x : Space d => (φ x : ℂ)) :=
  (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).ofReal

theorem testFourier_add {d : ℕ} (φ ψ : Test d) (ζ : Space d) :
    testFourier (φ + ψ) ζ = testFourier φ ζ + testFourier ψ ζ := by
  have h := congrFun (VectorFourier.fourierIntegral_add (e := Real.fourierChar)
    (μ := (volume : Measure (Space d))) (L := innerₗ (Space d)) Real.continuous_fourierChar
    continuous_inner (integrable_test_complex φ) (integrable_test_complex ψ)) ζ
  have hf : (fun x : Space d => (((φ + ψ : Test d) x : ℝ) : ℂ)) =
      (fun x : Space d => (φ x : ℂ)) + (fun x : Space d => (ψ x : ℂ)) := by
    funext x
    simp only [Pi.add_apply]
    exact Complex.ofReal_add _ _
  unfold testFourier
  rw [hf]
  exact h

theorem testFourier_sub {d : ℕ} (φ ψ : Test d) (ζ : Space d) :
    testFourier (φ - ψ) ζ = testFourier φ ζ - testFourier ψ ζ := by
  have h := testFourier_add (φ - ψ) ψ ζ
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem integral_test_add {d : ℕ} (φ ψ : Test d) :
    ∫ x, (φ + ψ) x = (∫ x, φ x) + ∫ x, ψ x :=
  integral_add (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
    (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport)

theorem integral_test_sub {d : ℕ} (φ ψ : Test d) :
    ∫ x, (φ - ψ) x = (∫ x, φ x) - ∫ x, ψ x :=
  integral_sub (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
    (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport)

/-- Lemma 2.2 with the constant `κ_d`, for every realization of the pinned field. -/
theorem normalizedField_spectral_variance_const (d : Dimension)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Distribution d.1}
    (hh : HigherDimLQGMetric.IsNormalizedLGF h P) (φ : Test d.1) (hφ : ∫ x, φ x = 0) :
    Var[(fun ω => h ω φ); P] = spectralVarianceConstant d *
      ∫ ζ : Space d.1, ‖ζ‖ ^ (-(d.1 : ℝ)) * ‖testFourier φ ζ‖ ^ 2 := by
  rw [← radialSpectralCoefficient_eq_spectralVarianceConstant d (standardNoiseKernel d.1)]
  exact normalizedField_spectral_variance d _ hh φ hφ

/-- The polarized form of Lemma 2.2: the covariance of two zero-integral test pairings is
`κ_d ∫ Re(conj φ̂ ψ̂) |ζ|^{-d} dζ`. -/
theorem normalizedField_spectral_covariance (d : Dimension)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Distribution d.1}
    (hh : HigherDimLQGMetric.IsNormalizedLGF h P) (φ ψ : Test d.1)
    (hφ : ∫ x, φ x = 0) (hψ : ∫ x, ψ x = 0) :
    cov[(fun ω => h ω φ), (fun ω => h ω ψ); P] = spectralVarianceConstant d *
      ∫ ζ : Space d.1, ‖ζ‖ ^ (-(d.1 : ℝ)) *
        (starRingEnd ℂ (testFourier φ ζ) * testFourier ψ ζ).re := by
  have hG := hh.1.gaussian
  have := hG.isProbabilityMeasure
  have hX : MemLp (fun ω => h ω φ) 2 P := (hG.hasGaussianLaw_eval ⟨φ, hφ⟩).memLp_two
  have hY : MemLp (fun ω => h ω ψ) 2 P := (hG.hasGaussianLaw_eval ⟨ψ, hψ⟩).memLp_two
  have hp0 : ∫ x, (φ + ψ) x = 0 := by rw [integral_test_add, hφ, hψ, add_zero]
  have hm0 : ∫ x, (φ - ψ) x = 0 := by rw [integral_test_sub, hφ, hψ, sub_zero]
  have hvp := normalizedField_spectral_variance_const d hh (φ + ψ) hp0
  have hvm := normalizedField_spectral_variance_const d hh (φ - ψ) hm0
  have hap : (fun ω => h ω (φ + ψ)) = (fun ω => h ω φ) + (fun ω => h ω ψ) := by
    funext ω; simp only [map_add, Pi.add_apply]
  have ham : (fun ω => h ω (φ - ψ)) = (fun ω => h ω φ) - (fun ω => h ω ψ) := by
    funext ω; simp only [map_sub, Pi.sub_apply]
  rw [hap, variance_add hX hY] at hvp
  rw [ham, variance_sub hX hY] at hvm
  have hIp : Integrable (fun ζ : Space d.1 =>
      ‖ζ‖ ^ (-(d.1 : ℝ)) * ‖testFourier (φ + ψ) ζ‖ ^ 2) :=
    integrable_spectral_variance d (φ + ψ) hp0
  have hIm : Integrable (fun ζ : Space d.1 =>
      ‖ζ‖ ^ (-(d.1 : ℝ)) * ‖testFourier (φ - ψ) ζ‖ ^ 2) :=
    integrable_spectral_variance d (φ - ψ) hm0
  have hint : (∫ ζ : Space d.1, ‖ζ‖ ^ (-(d.1 : ℝ)) * ‖testFourier (φ + ψ) ζ‖ ^ 2) -
      (∫ ζ : Space d.1, ‖ζ‖ ^ (-(d.1 : ℝ)) * ‖testFourier (φ - ψ) ζ‖ ^ 2) =
      4 * ∫ ζ : Space d.1, ‖ζ‖ ^ (-(d.1 : ℝ)) *
        (starRingEnd ℂ (testFourier φ ζ) * testFourier ψ ζ).re := by
    rw [← integral_sub hIp hIm, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with ζ
    rw [testFourier_add, testFourier_sub]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]
    ring
  have hcov : cov[(fun ω => h ω φ), (fun ω => h ω ψ); P] =
      (Var[(fun ω => h ω φ) + (fun ω => h ω ψ); P] -
        Var[(fun ω => h ω φ) - (fun ω => h ω ψ); P]) / 4 := by
    rw [variance_add hX hY, variance_sub hX hY]; ring
  rw [hcov, variance_add hX hY, variance_sub hX hY]
  have key : Var[(fun ω => h ω φ); P] + 2 * cov[(fun ω => h ω φ), (fun ω => h ω ψ); P] +
      Var[(fun ω => h ω ψ); P] - (Var[(fun ω => h ω φ); P] -
        2 * cov[(fun ω => h ω φ), (fun ω => h ω ψ); P] + Var[(fun ω => h ω ψ); P]) =
      spectralVarianceConstant d * (4 * ∫ ζ : Space d.1, ‖ζ‖ ^ (-(d.1 : ℝ)) *
        (starRingEnd ℂ (testFourier φ ζ) * testFourier ψ ζ).re) := by
    rw [hvp, hvm, ← hint]; ring
  rw [key]; ring

/-- Lemma 2.2 for the canonical whole-space law, polarized. -/
theorem wholeSpace_spectral_covariance (d : Dimension) (φ ψ : Test d.1)
    (hφ : ∫ x, φ x = 0) (hψ : ∫ x, ψ x = 0) :
    cov[(fun h : Distribution d.1 => h φ), (fun h : Distribution d.1 => h ψ); wholeSpaceLaw d] =
      spectralVarianceConstant d * ∫ ζ : Space d.1, ‖ζ‖ ^ (-(d.1 : ℝ)) *
        (starRingEnd ℂ (testFourier φ ζ) * testFourier ψ ζ).re :=
  normalizedField_spectral_covariance d (wholeSpaceLaw_characterization d).2.1 φ ψ hφ hψ

/-- A nonzero zero-integral test has strictly positive spectral energy: Plancherel turns a
vanishing weighted energy into a vanishing `L²` norm. -/
theorem spectralEnergy_pos (d : Dimension) (φ : Test d.1) (hφ : ∫ x, φ x = 0)
    {x₀ : Space d.1} (hx₀ : φ x₀ ≠ 0) :
    0 < ∫ ζ : Space d.1, ‖ζ‖ ^ (-(d.1 : ℝ)) * ‖testFourier φ ζ‖ ^ 2 := by
  have hI : Integrable (fun ζ : Space d.1 => ‖ζ‖ ^ (-(d.1 : ℝ)) * ‖testFourier φ ζ‖ ^ 2) :=
    integrable_spectral_variance d φ hφ
  have hnn : 0 ≤ fun ζ : Space d.1 => ‖ζ‖ ^ (-(d.1 : ℝ)) * ‖testFourier φ ζ‖ ^ 2 :=
    fun ζ => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)
  have : NeZero d.1 := ⟨by have := d.2; omega⟩
  refine lt_of_le_of_ne (integral_nonneg hnn) fun h0 => ?_
  have hae := (integral_eq_zero_iff_of_nonneg hnn hI).1 h0.symm
  have hF : (fun ζ : Space d.1 => ‖testFourier φ ζ‖ ^ 2) =ᵐ[volume] 0 := by
    filter_upwards [hae, Measure.ae_ne volume (0 : Space d.1)] with ζ hζ hne
    have hw : 0 < ‖ζ‖ ^ (-(d.1 : ℝ)) := Real.rpow_pos_of_pos (norm_pos_iff.2 hne) _
    have hz : ‖ζ‖ ^ (-(d.1 : ℝ)) * ‖testFourier φ ζ‖ ^ 2 = 0 := hζ
    simpa only [Pi.zero_apply, hw.ne', false_or] using mul_eq_zero.1 hz
  have hplan := SchwartzMap.integral_norm_sq_fourier (HigherDimLQGMetric.testComplexSchwartz φ)
  rw [SchwartzMap.fourier_coe] at hplan
  have hco : (HigherDimLQGMetric.testComplexSchwartz φ : Space d.1 → ℂ) =
      fun x => (φ x : ℂ) := rfl
  rw [hco] at hplan
  have hleft : (∫ ζ : Space d.1, ‖𝓕 (fun x : Space d.1 => (φ x : ℂ)) ζ‖ ^ 2) = 0 :=
    integral_eq_zero_of_ae hF
  have hright : 0 < ∫ x : Space d.1, ‖(φ x : ℂ)‖ ^ 2 := by
    have hpos := Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (μ := (volume : Measure (Space d.1))) (f := (φ : Space d.1 → ℝ) * (φ : Space d.1 → ℝ))
      (φ.continuous.mul φ.continuous) (φ.hasCompactSupport.mul_left)
      (fun x => mul_self_nonneg (φ x)) (mul_ne_zero hx₀ hx₀)
    refine hpos.trans_le (le_of_eq (integral_congr_ae (ae_of_all _ fun x => ?_)))
    simp only [Pi.mul_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact (sq (φ x)).symm
  rw [← hplan, hleft] at hright
  exact lt_irrefl _ hright

/-- An explicit nonzero zero-integral test: the unit bump minus its translate by `3e₁`. -/
def dipoleTest (d : Dimension) : Test d.1 :=
  HigherDimLQGMetric.theta d.1 -
    HigherDimLQGMetric.testAffinePull 1 ((3 : ℝ) • HigherDimLFPP.e₁ d.1) (HigherDimLQGMetric.theta d.1)

theorem integral_dipoleTest (d : Dimension) : ∫ x, dipoleTest d x = 0 := by
  rw [dipoleTest, integral_test_sub, HigherDimLQGMetric.integral_theta,
    HigherDimLQGMetric.integral_testAffinePull _ one_pos, HigherDimLQGMetric.integral_theta]
  simp

theorem exists_dipoleTest_ne_zero (d : Dimension) : ∃ x : Space d.1, dipoleTest d x ≠ 0 := by
  have hθ : ∃ x : Space d.1, HigherDimLQGMetric.theta d.1 x ≠ 0 := by
    by_contra hall
    push Not at hall
    have h1 := HigherDimLQGMetric.integral_theta (d := d.1)
    simp only [hall, integral_zero] at h1
    exact zero_ne_one h1
  obtain ⟨x, hx⟩ := hθ
  have hxn : ‖x‖ < 1 := by
    by_contra hge
    exact hx (HigherDimLQGMetric.theta_eq_zero (not_lt.1 hge))
  refine ⟨x, ?_⟩
  have he : ‖HigherDimLFPP.e₁ d.1‖ = 1 := HigherDimLFPP.norm_e₁ (by have := d.2; omega)
  have hfar : 1 ≤ ‖(1 : ℝ)⁻¹ • (x - (3 : ℝ) • HigherDimLFPP.e₁ d.1)‖ := by
    rw [inv_one, one_smul]
    have h3 : ‖(3 : ℝ) • HigherDimLFPP.e₁ d.1‖ = 3 := by
      rw [norm_smul, he]; norm_num
    have htri := norm_sub_norm_le ((3 : ℝ) • HigherDimLFPP.e₁ d.1) x
    rw [h3, norm_sub_rev] at htri
    linarith
  have h0 : HigherDimLQGMetric.testAffinePull 1 ((3 : ℝ) • HigherDimLFPP.e₁ d.1)
      (HigherDimLQGMetric.theta d.1) x = 0 := by
    rw [HigherDimLQGMetric.testAffinePull_apply one_ne_zero]
    exact HigherDimLQGMetric.theta_eq_zero hfar
  change HigherDimLQGMetric.theta d.1 x - _ ≠ 0
  rw [h0, sub_zero]
  exact hx

theorem dipoleTest_spectralEnergy_pos (d : Dimension) :
    0 < ∫ ζ : Space d.1, ‖ζ‖ ^ (-(d.1 : ℝ)) * ‖testFourier (dipoleTest d) ζ‖ ^ 2 := by
  obtain ⟨x, hx⟩ := exists_dipoleTest_ne_zero d
  exact spectralEnergy_pos d _ (integral_dipoleTest d) hx

/-- Constant identification (XR-1): any coefficient that reproduces the logarithmic energy of
one nonzero zero-integral test through the spectral formula is `κ_d`. -/
theorem eq_spectralVarianceConstant_of_formula (d : Dimension) {κ : ℝ} (φ : Test d.1)
    (hφ : ∫ x, φ x = 0) {x₀ : Space d.1} (hx₀ : φ x₀ ≠ 0)
    (hκ : HigherDimLQGMetric.logCovRd φ φ = κ *
      ∫ ζ : Space d.1, ‖ζ‖ ^ (-(d.1 : ℝ)) * ‖testFourier φ ζ‖ ^ 2) :
    κ = spectralVarianceConstant d := by
  have hd := logCov_eq_radialSpectralCoefficient d (standardNoiseKernel d.1) φ hφ
  rw [radialSpectralCoefficient_eq_spectralVarianceConstant] at hd
  have hpos := spectralEnergy_pos d φ hφ hx₀
  exact mul_right_cancel₀ hpos.ne' (hκ.symm.trans hd)

/-- The same identification when the formula is known for every zero-integral test, as in
`HigherDimLQGMetric.logCovRd_eq_fourier` and the E-23 exports. -/
theorem eq_spectralVarianceConstant (d : Dimension) {κ : ℝ}
    (hκ : ∀ φ : HigherDimLQGMetric.TestRd0 d.1, HigherDimLQGMetric.logCovRd φ.1 φ.1 = κ *
      ∫ ζ : Space d.1, ‖ζ‖ ^ (-(d.1 : ℝ)) * ‖𝓕 (fun x : Space d.1 => (φ.1 x : ℂ)) ζ‖ ^ 2) :
    κ = spectralVarianceConstant d := by
  obtain ⟨x, hx⟩ := exists_dipoleTest_ne_zero d
  exact eq_spectralVarianceConstant_of_formula d (dipoleTest d) (integral_dipoleTest d) hx
    (hκ ⟨dipoleTest d, integral_dipoleTest d⟩)

end PositiveQMetric
