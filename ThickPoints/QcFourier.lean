import ThickPoints.QcDefs

/-! Step M3, part 2: convolution with an inverse transform; a family of Schwartz functions whose transforms are bumps. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric
open scoped SchwartzMap FourierTransform RealInnerProductSpace ContDiff

namespace ThickPoints.Qc

variable {m : ℕ}

/-- `(𝓕⁻ψ) ∗ κ = 𝓕⁻(ψ 𝓕κ)`, by Fubini only. -/
lemma conv_fourierInv (ψ : 𝓢(Space m, ℂ)) {κ : Space m → ℂ} (hκ : Integrable κ) (x : Space m) :
    ∫ y, κ y * (𝓕⁻ ψ) (x - y) = 𝓕⁻ (fun ζ => ψ ζ * 𝓕 κ ζ) x := by
  set f : Space m → ℂ := fun ζ => Complex.exp (((2 * Real.pi * ⟪ζ, x⟫ : ℝ) : ℂ) * Complex.I) * ψ ζ with hf
  have hfi : Integrable f := by
    refine ψ.integrable.norm.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun ζ => ?_)
    rw [hf]; simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, le_refl]
  have h1 : ∀ y, (𝓕⁻ ψ) (x - y) = 𝓕 f y := fun y => by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    simp only [hf, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2
    rw [inner_sub_right]; push_cast; ring
  have h2 : ∫ y, 𝓕 f y • κ y = ∫ ζ, f ζ • 𝓕 κ ζ := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (Space m))
      Real.continuous_fourierChar continuous_inner hfi hκ
  rw [Real.fourierInv_eq']
  simp only [smul_eq_mul] at h2 ⊢
  calc ∫ y, κ y * (𝓕⁻ ψ) (x - y) = ∫ y, 𝓕 f y * κ y := integral_congr_ae (Eventually.of_forall fun y => by simp only [h1, mul_comm])
    _ = _ := h2.trans (integral_congr_ae (Eventually.of_forall fun ζ => by simp only [hf, mul_assoc]))

/-- `∫ 𝓕⁻F = F(0)`. -/
lemma integral_fourierInv (F : 𝓢(Space m, ℂ)) : ∫ x, (𝓕⁻ F) x = F 0 := by
  have h : 𝓕 (𝓕⁻ F) = F := FourierTransform.fourier_fourierInv_eq F
  have h' := congrArg (fun G : 𝓢(Space m, ℂ) => G 0) h
  simp only [SchwartzMap.fourier_coe, Real.fourier_eq'] at h'
  simpa using h'

/-- Schwartz functions with integral one and small moment whose transforms have compact support. -/
lemma exists_bump {ε : ℝ} (hε : 0 < ε) : ∃ F : 𝓢(Space m, ℂ), HasCompactSupport F ∧ F 0 = 1 ∧
    ∫ x, ‖(𝓕⁻ F) x‖ * min 1 (‖x‖ ^ (1 / 2 : ℝ)) ≤ ε := by
  let b : ContDiffBump (0 : Space m) := ⟨1, 2, one_pos, one_lt_two⟩
  have hbs : ∀ δ : ℝ, 0 < δ → HasCompactSupport fun ζ : Space m => ((b (δ • ζ) : ℝ) : ℂ) := fun δ hδ =>
    ((b.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero δ hδ.ne')).comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero)
  have hbd : ∀ δ : ℝ, ContDiff ℝ ∞ fun ζ : Space m => ((b (δ • ζ) : ℝ) : ℂ) := fun δ =>
    Complex.ofRealCLM.contDiff.comp (b.contDiff.comp (contDiff_const_smul δ))
  let F : ∀ δ : ℝ, 0 < δ → 𝓢(Space m, ℂ) := fun δ hδ => (hbs δ hδ).toSchwartzMap (hbd δ)
  let Φ : 𝓢(Space m, ℂ) := 𝓕⁻ (F 1 one_pos)
  have hF : ∀ δ (hδ : 0 < δ) x, (𝓕⁻ (F δ hδ)) x = ((δ ^ m)⁻¹ : ℝ) • Φ (δ⁻¹ • x) := fun δ hδ x => by
    simp only [Φ, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    have h := Measure.integral_comp_smul_of_nonneg (volume : Measure (Space m))
      (fun ζ => Complex.exp (((2 * Real.pi * ⟪ζ, δ⁻¹ • x⟫ : ℝ) : ℂ) * Complex.I) • (F 1 one_pos) ζ) δ (hR := hδ.le)
    rw [finrank_euclideanSpace, Fintype.card_fin] at h
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    have h3 : ⟪δ • ζ, δ⁻¹ • x⟫ = ⟪ζ, x⟫ := by
      rw [real_inner_smul_left, real_inner_smul_right]; field_simp
    have h4 : (F δ hδ) ζ = (F 1 one_pos) (δ • ζ) := by
      simp only [F, HasCompactSupport.toSchwartzMap_toFun, one_smul]
    simp only [h3, h4]
  have hw : Continuous fun x : Space m => min 1 (‖x‖ ^ (1 / 2 : ℝ)) :=
    continuous_const.min (continuous_norm.rpow_const fun _ => Or.inr (by norm_num))
  have hint : ∀ δ (hδ : 0 < δ), ∫ x, ‖(𝓕⁻ (F δ hδ)) x‖ * min 1 (‖x‖ ^ (1 / 2 : ℝ)) =
      ∫ x, ‖Φ x‖ * min 1 (‖δ • x‖ ^ (1 / 2 : ℝ)) := fun δ hδ => by
    have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Space m))
      (fun x => ‖Φ x‖ * min 1 (‖δ • x‖ ^ (1 / 2 : ℝ))) hδ.le
    rw [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at h
    rw [← mul_right_inj' (pow_pos hδ m).ne', ← h, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hF, norm_smul, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul, norm_inv, norm_pow, Real.norm_of_nonneg hδ.le]
    have := (pow_pos hδ m).ne'
    field_simp
  have hlim : Tendsto (fun δ : ℝ => ∫ x, ‖Φ x‖ * min 1 (‖δ • x‖ ^ (1 / 2 : ℝ))) (𝓝[>] 0) (𝓝 (∫ _ : Space m, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖Φ x‖)
      (Eventually.of_forall fun δ => ((Φ.continuous.norm).mul (hw.comp (continuous_const_smul δ))).aestronglyMeasurable)
      (Eventually.of_forall fun δ => Eventually.of_forall fun x => ?_) Φ.integrable.norm (Eventually.of_forall fun x => ?_)
    · have h0 : 0 ≤ min 1 (‖δ • x‖ ^ (1 / 2 : ℝ)) := le_min zero_le_one (by positivity)
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) h0)]
      exact mul_le_of_le_one_right (norm_nonneg _) (min_le_left _ _)
    · have h : Continuous fun δ : ℝ => ‖Φ x‖ * min 1 (‖δ • x‖ ^ (1 / 2 : ℝ)) :=
        continuous_const.mul (hw.comp (by fun_prop : Continuous fun δ : ℝ => δ • x))
      have h' := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [Real.zero_rpow] using h'
  rw [integral_zero] at hlim
  obtain ⟨δ, hδε, hδ⟩ := ((hlim.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin).exists
  refine ⟨F δ hδ, hbs δ hδ, ?_, (hint δ hδ).le.trans hδε.le⟩
  simp only [F, HasCompactSupport.toSchwartzMap_toFun, smul_zero]
  rw [b.one_of_mem_closedBall (by simp [b])]; simp

end ThickPoints.Qc
