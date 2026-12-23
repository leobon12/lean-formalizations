import NonposCharge.Proofs.S13ResPlan
import NonposCharge.Proofs.S13ResRad
import NonposCharge.Proofs.S13ResVers
import Mathlib.Analysis.Fourier.Convolution

/-!
# The transforms of the two kinds of kernels (for Lemma 13.1)

`h_t(x) - Ψ_t * h(x)` has the transform `k(u,ξ) e(x,ξ) (1_{u > 2^{-t}} - m_t(ξ))` (`isSpec_evec`), `h(φ)` for `∫ φ = 0` the transform `k(u,ξ) φ̂(ξ)` (`isSpec_test`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set FourierTransform
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP (scaleKernel)
open scoped RealInnerProductSpace ComplexConjugate NNReal Convolution

namespace NonposCharge.Proofs.S13Res

variable {d : ℕ} (K : NoiseKernel d)

/-- `k(u,ξ) = u^{(d-1)/2} K̂(2πuξ)`, `u > 0`. -/
def kh (p : ℝ × Space d) : ℝ := if 0 < p.1 then p.1 ^ (((d : ℝ) - 1) / 2) * cosHat K.1 (p.1 • ((2 * Real.pi) • p.2)) else 0

/-- `e(x,ξ) = exp(-2πi x·ξ)`. -/
def ex (x ξ : Space d) : ℂ := (Real.fourierChar (-⟪x, ξ⟫) : ℂ)

theorem norm_ex (x ξ : Space d) : ‖ex x ξ‖ = 1 := Circle.norm_coe _

theorem continuous_ex (x : Space d) : Continuous (ex x) :=
  continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id).neg)

theorem measurable_kh : Measurable (kh K) :=
  Measurable.ite (measurableSet_Ioi.preimage measurable_fst)
    ((measurable_fst.pow_const _).mul ((continuous_cosHat_K K).measurable.comp (measurable_fst.smul (continuous_snd.const_smul (2 * Real.pi)).measurable))) measurable_const

theorem fourier_refl {f : Space d → ℝ} (hf : Integrable f) (he : ∀ y, f (-y) = f y) (x ξ : Space d) :
    𝓕 (fun y => (f (x - y) : ℂ)) ξ = ex x ξ * (cosHat f ((2 * Real.pi) • ξ) : ℂ) := by
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar (volume : Measure (Space d)) (innerₗ (Space d)) (fun y => (f y : ℂ)) (-x)) ξ
  have h1 : (fun y => (f (x - y) : ℂ)) = (fun y => (f y : ℂ)) ∘ fun v => v + -x := by
    funext y
    rw [Function.comp_apply, ← he (x - y), neg_sub, sub_eq_add_neg]
  rw [h1, ← fourier_eq_cosHat hf he]
  refine h.trans ?_
  rw [Circle.smul_def, smul_eq_mul, ex, innerₗ_apply_apply, inner_neg_left]
  rfl

theorem K_scale_neg (u : ℝ) (y : Space d) : scaleKernel K.1 u (-y) = scaleKernel K.1 u y := by
  unfold scaleKernel; rw [smul_neg, K_neg]

theorem integrable_scale {u : ℝ} (hu : 0 < u) : Integrable (scaleKernel K.1 u) :=
  (((integrable_K K).comp_smul (inv_pos.2 hu).ne')).const_mul _

theorem cosHat_scale {u : ℝ} (hu : 0 < u) (ζ : Space d) : cosHat (scaleKernel K.1 u) ζ = u ^ (((d : ℝ) - 1) / 2) * cosHat K.1 (u • ζ) := by
  have h4 := Measure.integral_comp_inv_smul_of_nonneg volume (fun y : Space d => K.1 y * Real.cos ⟪y, u • ζ⟫) hu.le
  have h5 : ∀ x : Space d, ⟪u⁻¹ • x, u • ζ⟫ = ⟪x, ζ⟫ := fun x => by
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, inv_mul_cancel_left₀ hu.ne']
  simp only [h5, finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at h4
  simp only [cosHat, scaleKernel, mul_assoc]
  rw [integral_const_mul, h4, ← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hu]
  congr 2; ring

theorem fourier_scale {u : ℝ} (hu : 0 < u) (x ξ : Space d) : 𝓕 (fun y => (scaleKernel K.1 u (x - y) : ℂ)) ξ = ex x ξ * (kh K (u, ξ) : ℂ) := by
  rw [fourier_refl (integrable_scale K hu) (K_scale_neg K u), cosHat_scale K hu, kh, ite_eq_left hu]

theorem wnsConv_eq_conv (u : ℝ) (φ : Space d → ℝ) :
    (fun y => (KernelBand.wnsConv K u y φ : ℂ)) = (fun z => (φ z : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] fun z => (scaleKernel K.1 u z : ℂ) := by
  funext y
  rw [convolution_def, KernelBand.wnsConv, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  beta_reduce
  rw [← K_scale_neg K u (z - y), neg_sub, ContinuousLinearMap.mul_apply', Complex.ofReal_mul, mul_comm]

theorem fourier_wnsConv {u : ℝ} (hu : 0 < u) {φ : Space d → ℝ} (hφ : Integrable φ) (ξ : Space d) :
    𝓕 (fun y => (KernelBand.wnsConv K u y φ : ℂ)) ξ = 𝓕 (fun z => (φ z : ℂ)) ξ * (kh K (u, ξ) : ℂ) := by
  have h1 : Integrable fun z => (φ z : ℂ) := hφ.ofReal
  have h2 : Integrable fun z => (scaleKernel K.1 u z : ℂ) := (integrable_scale K hu).ofReal
  rw [wnsConv_eq_conv, Real.fourier_mul_convolution_eq h1 h2, fourier_eq_cosHat (integrable_scale K hu) (K_scale_neg K u), cosHat_scale K hu, kh, ite_eq_left hu]

theorem integrable_wnsConv {u : ℝ} (hu : 0 < u) {φ : Space d → ℝ} (hφ : Integrable φ) : Integrable fun y => KernelBand.wnsConv K u y φ := by
  have h1 : Integrable fun z => (φ z : ℂ) := hφ.ofReal
  have h2 : Integrable fun z => (scaleKernel K.1 u z : ℂ) := (integrable_scale K hu).ofReal
  have h := h1.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) h2
  rw [← wnsConv_eq_conv] at h
  simpa using h.re

theorem continuous_fourier_real {φ : Space d → ℝ} (hφ : Integrable φ) : Continuous (𝓕 fun z => (φ z : ℂ)) := by
  have h1 : Integrable fun z => (φ z : ℂ) := hφ.ofReal
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (L := innerₗ (Space d)) (by exact continuous_inner) h1

variable [NeZero d]

theorem isSpec_test (φ : ZeroMeanTest d) : IsSpec (testNoiseVector K φ) (fun p => 𝓕 (fun z => (φ.1 z : ℂ)) p.2 * (kh K p : ℂ)) := by
  have hφ : Integrable (φ.1 : Space d → ℝ) := integrable_testOn φ.1
  refine ⟨((continuous_fourier_real hφ).measurable.comp measurable_snd |>.mul (Complex.measurable_ofReal.comp (measurable_kh K))).aestronglyMeasurable, ?_⟩
  have h1 : ∀ᵐ u : ℝ, ∀ᵐ y : Space d, testNoiseVector K φ (u, y) = KernelBand.wnsFn K (Ioi 0) (φ.1 : Space d → ℝ) (u, y) :=
    Measure.ae_ae_of_ae_prod (coeFn_testNoiseVector K φ)
  filter_upwards [h1] with u hu
  by_cases h0 : 0 < u
  · have h2 : ∀ᵐ y : Space d, testNoiseVector K φ (u, y) = KernelBand.wnsConv K u y φ.1 := by
      filter_upwards [hu] with y hy; exact hy.trans (indicator_of_mem (show u ∈ Ioi (0 : ℝ) from h0) _)
    refine ⟨(integrable_wnsConv K h0 hφ).congr (by filter_upwards [h2] with y hy; exact hy.symm), fun ξ => ?_⟩
    rw [Real.fourier_congr_ae (f₂ := fun y => (KernelBand.wnsConv K u y φ.1 : ℂ)) (by filter_upwards [h2] with y hy; rw [hy]), fourier_wnsConv K h0 hφ]
  · have h2 : ∀ᵐ y : Space d, testNoiseVector K φ (u, y) = 0 := by
      filter_upwards [hu] with y hy; exact hy.trans (indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from h0) _)
    refine ⟨(integrable_zero _ _ _).congr (by filter_upwards [h2] with y hy; exact hy.symm), fun ξ => ?_⟩
    rw [Real.fourier_congr_ae (f₂ := fun y => 0) (by filter_upwards [h2] with y hy; rw [hy, Complex.ofReal_zero])]
    simp [kh, h0, Real.fourier_eq]

variable {K} (Ψ : ResidKernel K)

/-- `m_t(ξ)`, the transform of `Ψ_t`. -/
def mt (K : NoiseKernel d) (t : ℝ) (ξ : Space d) : ℝ := residHat K ((2 : ℝ) ^ (-t) * ‖(2 * Real.pi) • ξ‖)

omit [NeZero d] in
theorem dil_neg (t : ℝ) (y : Space d) : Ψ.dil t (-y) = Ψ.dil t y := by
  unfold ResidKernel.dil; rw [smul_neg, Ψ.radial _ _ (norm_neg _)]

omit [NeZero d] in
theorem integrable_dil (t : ℝ≥0) : Integrable (Ψ.dil t) := by
  obtain ⟨A, _, hA⟩ := (nice_dil Ψ t.2).exists_adm
  exact hA.integrable

theorem evec_slice (t : ℝ≥0) (x : Space d) : ∀ᵐ u : ℝ, ∀ᵐ y : Space d, evec Ψ t x (u, y) =
    if 0 < u then (if (2 : ℝ) ^ (-(t : ℝ)) < u then scaleKernel K.1 u (x - y) else 0) - KernelBand.wnsConv K u y (fun z => Ψ.dil t (x - z)) else 0 := by
  have hr : (0 : ℝ) < (2 : ℝ) ^ (-(t : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : (2 : ℝ) ^ (-(t : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)
  set B : WhiteNoiseIndex d := if t = 0 then 0 else HigherDimLFPP.bandVec K.1 ((2 : ℝ) ^ (-(t : ℝ))) ((2 : ℝ) ^ (-(0 : ℝ))) x with hB
  have hb : (B : ℝ × Space d → ℝ) =ᵐ[volume] HigherDimLFPP.bandKernel K.1 ((2 : ℝ) ^ (-(t : ℝ))) 1 x := by
    rw [hB]; split_ifs with h
    · subst h
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (ℝ × Space d))] with p hp
      rw [hp]; simp [HigherDimLFPP.bandKernel]
    · have := HigherDimLFPP.coeFn_bandVec K.2 hr ((2 : ℝ) ^ (-(0 : ℝ))) x
      simpa using this
  have h1 : ∀ᵐ p : ℝ × Space d, evec Ψ t x p = HigherDimLFPP.bandKernel K.1 ((2 : ℝ) ^ (-(t : ℝ))) 1 x p + coarseRepresentative K ⟨1, zero_lt_one⟩ x p -
      tfun K (fun z => Ψ.dil t (x - z)) p := by
    filter_upwards [Lp.coeFn_sub (B + coarseVector K ⟨1, zero_lt_one⟩ x) (cvec K (nice_dil Ψ t.2) x), Lp.coeFn_add B (coarseVector K ⟨1, zero_lt_one⟩ x),
      hb, coeFn_coarseVector K ⟨1, zero_lt_one⟩ x, coeFn_cvec K (nice_dil Ψ t.2) x] with p a1 a2 a3 a4 a5
    rw [evec, ← hB, a1, Pi.sub_apply, a2, Pi.add_apply, a3, a4, a5]
    rfl
  filter_upwards [Measure.ae_ae_of_ae_prod h1, compl_mem_ae_iff.2 (measure_singleton (1 : ℝ))] with u hu hu1
  filter_upwards [hu] with y hy
  have hu1 : u ≠ 1 := hu1
  refine (hy.trans (congrArg (fun q => _ - q) (tfun_eq K ((nice_dil Ψ t.2).integrable_refl x) (u, y)))).trans ?_
  rw [integral_dil_sub, one_mul]
  simp only [HigherDimLFPP.bandKernel, coarseRepresentative, indicator_apply, mem_Ioo, mem_Ici, mem_Ioi]
  rcases lt_or_ge u 1 with h | h
  · have h' : ¬ 1 ≤ u := not_le.2 h
    by_cases h0 : 0 < u
    · by_cases h2 : (2 : ℝ) ^ (-(t : ℝ)) < u <;> simp [h, h', h0, h2]
    · have h2 : ¬ (2 : ℝ) ^ (-(t : ℝ)) < u := fun h3 => h0 (hr.trans h3)
      simp [h', h0, h2]
  · have h0 : 0 < u := by linarith
    have h2 : (2 : ℝ) ^ (-(t : ℝ)) < u := lt_of_le_of_lt hr1 (lt_of_le_of_ne h (Ne.symm hu1))
    simp only [h, h0, h2, ite_true, not_lt.2 h, and_false, ite_false]
    ring_nf
    rfl

theorem isSpec_evec (t : ℝ≥0) (x : Space d) : IsSpec (evec Ψ t x)
    (fun p => (((if (2 : ℝ) ^ (-(t : ℝ)) < p.1 then 1 else 0) - mt K t p.2 : ℝ) : ℂ) * ex x p.2 * (kh K p : ℂ)) := by
  have hφ : Integrable (fun z => Ψ.dil t (x - z)) := (nice_dil Ψ t.2).integrable_refl x
  refine ⟨?_, ?_⟩
  · have h1 : Measurable fun p : ℝ × Space d => (if (2 : ℝ) ^ (-(t : ℝ)) < p.1 then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_Ioi.preimage measurable_fst) measurable_const measurable_const
    have h2 : Measurable fun p : ℝ × Space d => mt K t p.2 :=
      ((continuous_residHat K).comp (continuous_const.mul (continuous_const_smul _).norm)).measurable.comp measurable_snd
    exact (((Complex.measurable_ofReal.comp (h1.sub h2)).mul ((continuous_ex x).measurable.comp measurable_snd)).mul
      (Complex.measurable_ofReal.comp (measurable_kh K))).aestronglyMeasurable
  filter_upwards [evec_slice Ψ t x] with u hu
  by_cases h0 : 0 < u
  · simp only [h0, ite_true] at hu
    have hF : ∀ ξ, 𝓕 (fun z => (Ψ.dil t (x - z) : ℂ)) ξ = ex x ξ * (mt K t ξ : ℂ) := fun ξ => by
      rw [fourier_refl (integrable_dil Ψ t) (dil_neg Ψ t), cosHat_dil]; rfl
    have hi := integrable_wnsConv K h0 hφ
    have hi' : Integrable fun y => (KernelBand.wnsConv K u y (fun z => Ψ.dil t (x - z)) : ℂ) := hi.ofReal
    have hs : Integrable fun y => scaleKernel K.1 u (x - y) := (integrable_scale K h0).comp_sub_left x
    have hs' : Integrable fun y => (scaleKernel K.1 u (x - y) : ℂ) := hs.ofReal
    have key : ∀ c : ℝ, (∀ᵐ y : Space d, evec Ψ t x (u, y) = c * scaleKernel K.1 u (x - y) - KernelBand.wnsConv K u y (fun z => Ψ.dil t (x - z))) →
        Integrable (fun y => evec Ψ t x (u, y)) ∧ ∀ ξ, 𝓕 (fun y => (evec Ψ t x (u, y) : ℂ)) ξ = ((c - mt K t ξ : ℝ) : ℂ) * ex x ξ * (kh K (u, ξ) : ℂ) := by
      intro c hc
      refine ⟨((hs.const_mul c).sub hi).congr (by filter_upwards [hc] with y hy; exact hy.symm), fun ξ => ?_⟩
      rw [Real.fourier_congr_ae (f₂ := ((c : ℂ) • fun y => (scaleKernel K.1 u (x - y) : ℂ)) + (-1 : ℂ) • fun y => (KernelBand.wnsConv K u y (fun z => Ψ.dil t (x - z)) : ℂ))
        (by filter_upwards [hc] with y hy; rw [hy]; simp [sub_eq_add_neg])]
      have e1 := congrFun (VectorFourier.fourierIntegral_add (L := innerₗ (Space d)) (μ := (volume : Measure (Space d))) Real.continuous_fourierChar (by exact continuous_inner)
        (hs'.smul (c : ℂ)) (hi'.smul (-1 : ℂ))) ξ
      refine e1.trans ?_
      rw [Pi.add_apply, VectorFourier.fourierIntegral_const_smul, VectorFourier.fourierIntegral_const_smul, Pi.smul_apply, Pi.smul_apply]
      change (c : ℂ) • 𝓕 (fun y => (scaleKernel K.1 u (x - y) : ℂ)) ξ + (-1 : ℂ) • 𝓕 (fun y => (KernelBand.wnsConv K u y (fun z => Ψ.dil t (x - z)) : ℂ)) ξ = _
      rw [fourier_scale K h0, fourier_wnsConv K h0 hφ, hF]
      push_cast
      simp only [smul_eq_mul]; ring
    refine key (if (2 : ℝ) ^ (-(t : ℝ)) < u then 1 else 0) ?_
    filter_upwards [hu] with y hy
    rw [hy]; split_ifs <;> simp
  · simp only [h0, ite_false] at hu
    refine ⟨(integrable_zero _ _ _).congr (by filter_upwards [hu] with y hy; exact hy.symm), fun ξ => ?_⟩
    rw [Real.fourier_congr_ae (f₂ := fun y => 0) (by filter_upwards [hu] with y hy; rw [hy, Complex.ofReal_zero])]
    simp [kh, h0, Real.fourier_eq]

end NonposCharge.Proofs.S13Res
