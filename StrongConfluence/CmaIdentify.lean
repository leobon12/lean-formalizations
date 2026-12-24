import StrongConfluence.CmaWeight

/-!
# The Fourier transform of a uniform limit

`FT_eq_of_tendsto`: if integrable functions `θ_n` converge uniformly to an integrable `κ`, and their transforms converge in `L²(|ζ|^{-d}dζ)` to `w`, then `FT κ = w` almost everywhere. No bound of the `θ_n` at infinity is needed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology FourierTransform
open HigherDimLFPP (Rd)
open HigherDimLQGMetric
open scoped ENNReal ContDiff

namespace StrongConfluence.Cma

variable {d : ℕ}

theorem integral_FT_swap {f g : Rd d → ℝ} (hf : Integrable f) (hg : Integrable g) : ∫ ζ, g ζ • FT f ζ = ∫ x, (f x : ℂ) * FT g x := by
  have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip (μ := volume) (ν := volume) (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ (Rd d))
    Real.continuous_fourierChar continuous_inner hf.ofReal (hg.ofReal (𝕜 := ℂ))
  have h' : ∫ ζ, FT f ζ * (g ζ : ℂ) = ∫ x, (f x : ℂ) * FT g x := by simpa using! h
  rw [← h']
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  simp only [Complex.real_smul, mul_comm]

theorem integrable_FT {g : Rd d → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) : Integrable (FT g) := by
  let s : SchwartzMap (Rd d) ℂ := (hc.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
  have h : Integrable (𝓕 s : SchwartzMap (Rd d) ℂ) := (𝓕 s).integrable
  rwa [SchwartzMap.fourier_coe] at h

theorem tendsto_integral_smul (hd : 1 ≤ d) {g : Rd d → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) {F : ℕ → Rd d → ℂ} {w : Rd d → ℂ}
    (hF : ∀ n, MemLp (F n) 2 (wt d)) (hw : MemLp w 2 (wt d)) (h : Tendsto (fun n => eLpNorm (F n - w) 2 (wt d)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ζ, g ζ • F n ζ) atTop (𝓝 (∫ ζ, g ζ • w ζ)) := by
  obtain ⟨R, hR, hKR⟩ := hc.isCompact.isBounded.subset_ball_lt 0 0
  set ν := (volume : Measure (Rd d)).restrict (Metric.ball 0 R) with hν
  have hν2 : ∀ v : Rd d → ℂ, ∫ ζ, g ζ • v ζ = ∫ ζ, g ζ • v ζ ∂ν := fun v => by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun ζ hζ => ?_).symm
    rw [image_eq_zero_of_notMem_tsupport fun h => hζ (hKR h), zero_smul]
  simp_rw [hν2]
  have hle : ν ≤ ENNReal.ofReal (R ^ (d : ℝ)) • wt d := restrict_le_wt hd hR
  have hL : ∀ {v : Rd d → ℂ}, MemLp v 2 (wt d) → MemLp v 2 ν := fun hv => (hv.smul_measure ENNReal.ofReal_ne_top).mono_measure hle
  have hgL : MemLp g 2 ν := (hg.memLp_of_hasCompactSupport hc).restrict _
  have hint : ∀ {v : Rd d → ℂ}, MemLp v 2 (wt d) → Integrable (fun ζ => g ζ • v ζ) ν := fun hv =>
    memLp_one_iff_integrable.1 ((hL hv).smul (r := 1) hgL)
  refine tendsto_integral_of_L1' _ (hint hw).aestronglyMeasurable (Eventually.of_forall fun n => hint (hF n)) ?_
  set c : ℝ≥0∞ := eLpNorm g 2 ν * (ENNReal.ofReal (R ^ (d : ℝ))) ^ (1 / (2 : ℝ≥0∞)).toReal
  have hct : c ≠ ⊤ := ENNReal.mul_ne_top hgL.2.ne (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top)
  have hlim : Tendsto (fun n => c * eLpNorm (F n - w) 2 (wt d)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h (Or.inr hct)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) fun n => ?_
  have h1 : ((fun ζ => g ζ • F n ζ) - fun ζ => g ζ • w ζ) = g • (F n - w) := by funext ζ; simp [smul_sub]
  rw [h1]
  refine (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) ((hL (hF n)).sub (hL hw)).1 hgL.1).trans ?_
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ((eLpNorm_mono_measure _ hle).trans ?_)
  rw [eLpNorm_smul_measure_of_ne_top (by norm_num), smul_eq_mul]

/-- **Identification of the limit.** -/
theorem FT_eq_of_tendsto (hd : 1 ≤ d) {θ : ℕ → Rd d → ℝ} {κ : Rd d → ℝ} (hθ : ∀ n, Integrable (θ n)) (hκ : Integrable κ)
    (hu : TendstoUniformly θ κ atTop) (hF : ∀ n, MemLp (FT (θ n)) 2 (wt d)) {w : Rd d → ℂ} (hw : MemLp w 2 (wt d))
    (h : Tendsto (fun n => eLpNorm (FT (θ n) - w) 2 (wt d)) atTop (𝓝 0)) : ∀ᵐ ζ, FT κ ζ = w ζ := by
  refine ae_eq_of_integral_contDiff_smul_eq (continuous_FT hκ).locallyIntegrable (locallyIntegrable_of_memLp hd hw) fun g hg hc => ?_
  have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hc
  have h1 := tendsto_integral_smul hd hg.continuous hc hF hw h
  have h2 : ∀ {f : Rd d → ℝ}, Integrable f → Integrable (fun x => (f x : ℂ) * FT g x) := fun hf =>
    (hf.ofReal (𝕜 := ℂ)).mul_bdd (continuous_FT hgi).aestronglyMeasurable (ae_of_all _ (norm_FT_le g))
  have h3 : Tendsto (fun n => ∫ x, ((θ n x : ℂ) * FT g x - (κ x : ℂ) * FT g x)) atTop (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure (Rd d))) (l := atTop)
      (F := fun n x => (θ n x : ℂ) * FT g x - (κ x : ℂ) * FT g x) (f := fun _ => 0) (fun x => ‖FT g x‖)
      (Eventually.of_forall fun n => ((h2 (hθ n)).sub (h2 hκ)).aestronglyMeasurable) ?_ (integrable_FT hg hc).norm ?_
    · simpa using this
    · filter_upwards [Metric.tendstoUniformly_iff.1 hu 1 one_pos] with n hn
      refine ae_of_all _ fun x => ?_
      rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm, dist_comm]
      exact mul_le_of_le_one_left (norm_nonneg _) (hn x).le
    · refine ae_of_all _ fun x => ?_
      have := ((Complex.continuous_ofReal.tendsto _).comp (hu.tendsto_at x)).mul_const (FT g x)
      simpa using this.sub_const ((κ x : ℂ) * FT g x)
  have h4 : Tendsto (fun n => ∫ ζ, g ζ • FT (θ n) ζ) atTop (𝓝 (∫ ζ, g ζ • FT κ ζ)) := by
    simp_rw [integral_FT_swap (hθ _) hgi, integral_FT_swap hκ hgi]
    rw [← tendsto_sub_nhds_zero_iff]
    refine h3.congr fun n => ?_
    rw [integral_sub (h2 (hθ n)) (h2 hκ)]
  exact tendsto_nhds_unique h4 h1

end StrongConfluence.Cma
