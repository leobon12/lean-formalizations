import NonposCharge.Defs.S13
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Plancherel in the space variable for vectors of `L²(ℝ × ℝ^d)` (for Lemma 13.1)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set FourierTransform
open PositiveQMetric HigherDimLQGMetric
open scoped RealInnerProductSpace ComplexConjugate SchwartzMap ENNReal ContDiff

namespace NonposCharge.Proofs.S13Res

variable {d : ℕ}

/-- On `L¹ ∩ L²` the two Fourier transforms agree. -/
theorem fourier_toLp_ae {f : Space d → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) : (𝓕 (h2.toLp f) : Lp (α := Space d) ℂ 2 volume) =ᵐ[volume] 𝓕 f := by
  have hc : Continuous (𝓕 f) := by
    have := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (L := innerₗ (Space d)) (μ := (volume : Measure (Space d))) (by exact continuous_inner) h1
    exact this
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num)) hc.locallyIntegrable fun g hg hgs => ?_
  let G : 𝓢(Space d, ℂ) := (hgs.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
  have e1 := congrArg (fun T => T G) (Lp.fourier_toTemperedDistribution_eq (h2.toLp f))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at e1
  have hG : ∀ x, G x = (g x : ℂ) := fun x => rfl
  simp only [hG, SchwartzMap.fourier_coe] at e1
  have e2 : ∫ ξ, 𝓕 f ξ • G ξ = ∫ x, f x • 𝓕 (G : Space d → ℂ) x := by
    have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (Space d)) (μ := (volume : Measure (Space d))) (ν := (volume : Measure (Space d)))
      Real.continuous_fourierChar (by exact continuous_inner) h1 G.integrable
    have h3 : (innerₗ (Space d)).flip = innerₗ (Space d) := by ext x y; simp
    rw [h3] at h
    exact h
  calc ∫ x, g x • (𝓕 (h2.toLp f) : Lp (α := Space d) ℂ 2 volume) x = ∫ x, (g x : ℂ) • (𝓕 (h2.toLp f) : Lp (α := Space d) ℂ 2 volume) x := by simp
    _ = ∫ x, 𝓕 (G : Space d → ℂ) x • (h2.toLp f) x := e1.symm
    _ = ∫ x, f x • 𝓕 (G : Space d → ℂ) x := by
        refine integral_congr_ae ?_
        filter_upwards [h2.coeFn_toLp] with x hx
        rw [hx, smul_eq_mul, smul_eq_mul, mul_comm]
    _ = ∫ ξ, 𝓕 f ξ • G ξ := e2.symm
    _ = _ := integral_congr_ae (Eventually.of_forall fun x => by simp [hG, mul_comm])

theorem memLp_fourier {f : Space d → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) : MemLp (𝓕 f) 2 volume :=
  MemLp.ae_eq (fourier_toLp_ae h1 h2) (Lp.memLp (𝓕 (h2.toLp f) : Lp (α := Space d) ℂ 2 volume))

theorem eLpNorm_fourier {f : Space d → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) : eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume := by
  rw [← eLpNorm_congr_ae (fourier_toLp_ae h1 h2), ← eLpNorm_congr_ae h2.coeFn_toLp, ← Lp.enorm_def, ← Lp.enorm_def, ← ofReal_norm, ← ofReal_norm, Lp.norm_fourier_eq]

/-- Plancherel for real functions. -/
theorem integral_mul_eq {f g : Space d → ℝ} (hf : Integrable f) (hf2 : MemLp f 2) (hg : Integrable g) (hg2 : MemLp g 2) :
    ∫ y, f y * g y = (∫ ξ, 𝓕 (fun y => (f y : ℂ)) ξ * conj (𝓕 (fun y => (g y : ℂ)) ξ)).re := by
  have hF : MemLp (fun y => (f y : ℂ)) 2 volume := hf2.ofReal
  have hG : MemLp (fun y => (g y : ℂ)) 2 volume := hg2.ofReal
  have hF1 : Integrable (fun y => (f y : ℂ)) := hf.ofReal
  have hG1 : Integrable (fun y => (g y : ℂ)) := hg.ofReal
  have h := Lp.inner_fourier_eq (hG.toLp (fun y => (g y : ℂ))) (hF.toLp (fun y => (f y : ℂ)))
  rw [L2.inner_def, L2.inner_def] at h
  have e1 : ∫ ξ, 𝓕 (fun y => (f y : ℂ)) ξ * conj (𝓕 (fun y => (g y : ℂ)) ξ) = ∫ y, ((f y * g y : ℝ) : ℂ) := by
    refine Eq.trans (integral_congr_ae ?_) (h.trans (integral_congr_ae ?_))
    · filter_upwards [fourier_toLp_ae hF1 hF, fourier_toLp_ae hG1 hG] with ξ a b
      rw [a, b]; rfl
    · filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp] with y a b
      rw [a, b]; simp
  rw [e1, integral_complex_ofReal, Complex.ofReal_re]

/-- `T(u,·)` is the transform of `v(u,·)` for almost every `u`. -/
structure IsSpec (v : WhiteNoiseIndex d) (T : ℝ × Space d → ℂ) : Prop where
  meas : AEStronglyMeasurable T (volume.prod volume)
  spec : ∀ᵐ u : ℝ, Integrable (fun y => v (u, y)) ∧ ∀ ξ, 𝓕 (fun y => (v (u, y) : ℂ)) ξ = T (u, ξ)

theorem memLp_slice (v : WhiteNoiseIndex d) : ∀ᵐ u : ℝ, MemLp (fun y => v (u, y)) 2 := by
  have h1 : MemLp v 2 (volume.prod volume) := Lp.memLp v
  have h2 : Integrable (fun p => v p ^ 2) (volume.prod volume) := h1.integrable_sq
  filter_upwards [h2.prod_right_ae, h1.aestronglyMeasurable.prodMk_left] with u a b
  exact (memLp_two_iff_integrable_sq b).2 a

variable {v w : WhiteNoiseIndex d} {T U : ℝ × Space d → ℂ}

theorem IsSpec.memLp (h : IsSpec v T) : MemLp T 2 (volume.prod volume) := by
  refine ⟨h.meas, ?_⟩
  have h1 : MemLp v 2 (volume.prod volume) := Lp.memLp v
  have h2 := h1.eLpNorm_lt_top
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)] at h2 ⊢
  rw [lintegral_prod _ (h1.aestronglyMeasurable.enorm.pow_const _)] at h2
  rw [lintegral_prod _ (h.meas.enorm.pow_const _)]
  refine lt_of_eq_of_lt (lintegral_congr_ae ?_) h2
  filter_upwards [h.spec, memLp_slice v] with u a b
  have a1 : Integrable (fun y => (v (u, y) : ℂ)) := a.1.ofReal
  have b1 : MemLp (fun y => (v (u, y) : ℂ)) 2 volume := b.ofReal
  have h3 := eLpNorm_fourier a1 b1
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at h3
  have h4 := (ENNReal.rpow_left_injective (x := 1 / (2 : ℝ≥0∞).toReal) (by norm_num)) h3
  rw [show 𝓕 (fun y => (v (u, y) : ℂ)) = fun ξ => T (u, ξ) from funext a.2] at h4
  refine h4.trans (lintegral_congr fun y => ?_)
  rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]

theorem IsSpec.integrable (h : IsSpec v T) (h' : IsSpec w U) : Integrable (fun p => T p * conj (U p)) (volume.prod volume) :=
  h.memLp.integrable_mul h'.memLp.star

theorem IsSpec.inner_eq (h : IsSpec v T) (h' : IsSpec w U) : ⟪v, w⟫ = (∫ p, T p * conj (U p) ∂(volume.prod volume)).re := by
  have h1 : MemLp v 2 (volume.prod volume) := Lp.memLp v
  have h2 : MemLp w 2 (volume.prod volume) := Lp.memLp w
  have h3 : ⟪v, w⟫ = ∫ p, v p * w p ∂(volume.prod volume) := by
    rw [L2.inner_def]; exact integral_congr_ae (Eventually.of_forall fun p => by simp [mul_comm])
  have h4 : Integrable (fun p => (T p * conj (U p)).re) (volume.prod volume) := (h.integrable h').re
  have h5 : (∫ p, T p * conj (U p) ∂(volume.prod volume)).re = ∫ p, (T p * conj (U p)).re ∂(volume.prod volume) := (integral_re (h.integrable h')).symm
  have h6 : Integrable (fun p => v p * w p) (volume.prod volume) := h1.integrable_mul h2
  rw [h3, h5, integral_prod _ h6, integral_prod _ h4]
  refine integral_congr_ae ?_
  filter_upwards [h.spec, h'.spec, memLp_slice v, memLp_slice w, (h.integrable h').prod_right_ae] with u a a' b b' c
  refine (integral_mul_eq a.1 b a'.1 b').trans ?_
  simp only [a.2, a'.2]
  exact (integral_re c).symm

theorem IsSpec.add (h : IsSpec v T) (h' : IsSpec w U) : IsSpec (v + w) (fun p => T p + U p) := by
  refine ⟨h.meas.add h'.meas, ?_⟩
  have h1 : ∀ᵐ u : ℝ, ∀ᵐ y : Space d, (v + w : WhiteNoiseIndex d) (u, y) = v (u, y) + w (u, y) := Measure.ae_ae_of_ae_prod (Lp.coeFn_add v w)
  filter_upwards [h.spec, h'.spec, h1] with u a a' b
  refine ⟨(a.1.add a'.1).congr (by filter_upwards [b] with y hy; exact hy.symm), fun ξ => ?_⟩
  rw [Real.fourier_congr_ae (f₂ := (fun y => (v (u, y) : ℂ)) + fun y => (w (u, y) : ℂ)) (by filter_upwards [b] with y hy; rw [hy]; simp), ← a.2, ← a'.2]
  exact congrFun (VectorFourier.fourierIntegral_add (L := innerₗ (Space d)) Real.continuous_fourierChar (by exact continuous_inner) a.1.ofReal a'.1.ofReal) ξ

theorem IsSpec.smul (h : IsSpec v T) (c : ℝ) : IsSpec (c • v) (fun p => c * T p) := by
  refine ⟨h.meas.const_mul _, ?_⟩
  have h1 : ∀ᵐ u : ℝ, ∀ᵐ y : Space d, (c • v : WhiteNoiseIndex d) (u, y) = c * v (u, y) := Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c v)
  filter_upwards [h.spec, h1] with u a b
  refine ⟨(a.1.const_mul c).congr (by filter_upwards [b] with y hy; exact hy.symm), fun ξ => ?_⟩
  rw [Real.fourier_congr_ae (f₂ := (c : ℂ) • fun y => (v (u, y) : ℂ)) (by filter_upwards [b] with y hy; rw [hy]; simp), ← a.2]
  exact congrFun (VectorFourier.fourierIntegral_const_smul (L := innerₗ (Space d)) Real.fourierChar volume (fun y => (v (u, y) : ℂ)) (c : ℂ)) ξ

theorem IsSpec.congr (h : IsSpec v T) (hU : ∀ᵐ u : ℝ, ∀ ξ, T (u, ξ) = U (u, ξ)) (hm : AEStronglyMeasurable U (volume.prod volume)) : IsSpec v U := by
  refine ⟨hm, ?_⟩
  filter_upwards [h.spec, hU] with u a b
  exact ⟨a.1, fun ξ => (a.2 ξ).trans (b ξ)⟩

end NonposCharge.Proofs.S13Res
