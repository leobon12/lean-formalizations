import NonposCharge.Proofs.S13ResFour

/-!
# The cosine transform of the noise kernel (for Lemma 13.1)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP (e₁)
open scoped FourierTransform RealInnerProductSpace SchwartzMap

namespace NonposCharge.Proofs.S13Res

variable {d : ℕ} (K : NoiseKernel d)

theorem integrable_K : Integrable K.1 := K.2.continuous.integrable_of_hasCompactSupport K.2.hasCompactSupport

theorem K_neg (y : Space d) : K.1 (-y) = K.1 y := K.2.radial _ _ (norm_neg y)

/-- `K` as a complex Schwartz function. -/
def kS : 𝓢(Space d, ℂ) :=
  (K.2.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp K.2.contDiff)

theorem kS_apply (y : Space d) : kS K y = (K.1 y : ℂ) := rfl

theorem fourier_kS (ξ : Space d) : 𝓕 (kS K) ξ = (cosHat K.1 ((2 * Real.pi) • ξ) : ℂ) := by
  rw [SchwartzMap.fourier_coe]
  exact fourier_eq_cosHat (integrable_K K) (K_neg K) ξ

/-- `K̂` decays rapidly. -/
theorem cosHat_K_decay (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ : Space d, (1 + ‖ζ‖) ^ m * |cosHat K.1 ζ| ≤ C := by
  have h := fun ξ => SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (m, 0)) (k := m) (n := 0) le_rfl le_rfl (𝓕 (kS K)) ξ
  set A := 2 ^ m * (Finset.Iic (m, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) (𝓕 (kS K)) with hA
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have hp1 : 1 ≤ 2 * Real.pi := by nlinarith [Real.pi_gt_three]
  have hA0 : 0 ≤ A := (by positivity : (0 : ℝ) ≤ _).trans (h 0)
  refine ⟨(2 * Real.pi) ^ m * A, by positivity, fun ζ => ?_⟩
  have h1 := h ((2 * Real.pi)⁻¹ • ζ)
  rw [norm_iteratedFDeriv_zero, fourier_kS, smul_inv_smul₀ hp.ne', Complex.norm_real, Real.norm_eq_abs, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hp.le)] at h1
  have h2 : (1 + ‖ζ‖) ^ m ≤ (2 * Real.pi) ^ m * (1 + (2 * Real.pi)⁻¹ * ‖ζ‖) ^ m := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    rw [mul_add, mul_inv_cancel_left₀ hp.ne']; linarith
  calc (1 + ‖ζ‖) ^ m * |cosHat K.1 ζ| ≤ (2 * Real.pi) ^ m * (1 + (2 * Real.pi)⁻¹ * ‖ζ‖) ^ m * |cosHat K.1 ζ| := by gcongr
    _ ≤ _ := by rw [mul_assoc]; gcongr

theorem continuous_cosHat_K : Continuous (cosHat K.1) := continuous_cosHat (integrable_K K)

theorem integrable_cosHat_K : Integrable (cosHat K.1) := by
  obtain ⟨C, hC0, hC⟩ := cosHat_K_decay K (d + 1)
  refine ((integrable_one_add_norm (E := Space d) (μ := volume) (r := (d : ℝ) + 1) (by simp)).const_mul C).mono'
    (continuous_cosHat_K K).aestronglyMeasurable (Eventually.of_forall fun ζ => ?_)
  rw [Real.norm_eq_abs, Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  have := hC ζ
  rwa [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one] at this

theorem integrable_cosHat_K_sq : Integrable fun ζ => cosHat K.1 ζ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := cosHat_K_decay K 0
  simp only [pow_two]
  exact (integrable_cosHat_K K).mul_bdd (c := C) (continuous_cosHat_K K).aestronglyMeasurable
    (Eventually.of_forall fun ζ => by simpa using hC ζ)

/-- `∫ K(y) K(y+v) dy = (2π)^{-d} ∫ cos(v·ζ) K̂(ζ)² dζ`. -/
theorem autoCorr_eq (v : Space d) : HigherDimLFPP.autoCorr K.1 v = cpi d * ∫ ζ, cosHat K.1 ζ ^ 2 * Real.cos ⟪v, ζ⟫ := by
  have h1 : ∀ w, K.1 w = cpi d * ∫ ζ, cosHat K.1 ζ * Real.cos ⟪ζ, w⟫ := fun w =>
    (cosHat_inversion K.2.continuous (integrable_K K) (K_neg K) (integrable_cosHat_K K) w).symm
  have h2 : HigherDimLFPP.autoCorr K.1 v = ∫ y, ∫ ζ, cpi d * (K.1 y * (cosHat K.1 ζ * Real.cos ⟪ζ, y + v⟫)) := by
    unfold HigherDimLFPP.autoCorr
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [h1 (y + v), integral_const_mul, integral_const_mul]; ring
  have h3 : Integrable (Function.uncurry fun (y ζ : Space d) => cpi d * (K.1 y * (cosHat K.1 ζ * Real.cos ⟪ζ, y + v⟫))) (volume.prod volume) := by
    have h4 := (((integrable_K K).mul_prod (integrable_cosHat_K K)).mul_bdd (c := 1)
      (g := fun p : Space d × Space d => Real.cos ⟪p.2, p.1 + v⟫)
      (Real.continuous_cos.comp (continuous_snd.inner (continuous_fst.add continuous_const))).aestronglyMeasurable
      (Eventually.of_forall fun p => Real.abs_cos_le_one _)).const_mul (cpi d)
    refine h4.congr (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry]; ring
  rw [h2, integral_integral_swap h3, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  simp only
  have h5 : ∀ y, cpi d * (K.1 y * (cosHat K.1 ζ * Real.cos ⟪ζ, y + v⟫)) = cpi d * cosHat K.1 ζ *
      (Real.cos ⟪v, ζ⟫ * (K.1 y * Real.cos ⟪y, ζ⟫) - Real.sin ⟪v, ζ⟫ * (K.1 y * Real.sin ⟪y, ζ⟫)) := by
    intro y
    rw [real_inner_comm, inner_add_left, Real.cos_add]; ring
  simp_rw [h5]
  rw [integral_const_mul, integral_sub ((integrable_mul_cos (integrable_K K) ζ).const_mul _) ((integrable_mul_sin (integrable_K K) ζ).const_mul _),
    integral_const_mul, integral_const_mul, integral_mul_sin_of_even (K_neg K)]
  simp only [cosHat]; ring

/-- The transform of a radial function is radial. -/
theorem cosHat_radial {f : Space d → ℝ} (hf : ∀ x y, ‖x‖ = ‖y‖ → f x = f y) {ζ ζ' : Space d} (h : ‖ζ‖ = ‖ζ'‖) : cosHat f ζ = cosHat f ζ' := by
  set O := (Submodule.span ℝ {ζ - ζ'})ᗮ.reflection with hO
  have hOζ : O ζ = ζ' := Submodule.reflection_sub h
  unfold cosHat
  rw [← (O.measurePreserving).integral_comp O.toHomeomorph.measurableEmbedding (fun y => f y * Real.cos ⟪y, ζ'⟫)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [← hOζ, LinearIsometryEquiv.inner_map_map, hf (O y) y (LinearIsometryEquiv.norm_map _ _)]

variable [NeZero d]

theorem norm_e₁ : ‖e₁ d‖ = 1 := HigherDimLFPP.norm_e₁ NeZero.one_le

theorem cosHat_K_eq {ζ : Space d} : cosHat K.1 ζ = cosHat K.1 (‖ζ‖ • e₁ d) :=
  cosHat_radial K.2.radial (by rw [norm_smul, norm_e₁, mul_one, norm_norm])

end NonposCharge.Proofs.S13Res
