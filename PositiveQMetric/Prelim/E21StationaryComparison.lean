import PositiveQMetric.Prelim.E21StationaryVariance
import PositiveQMetric.Field.StationarySplit

/-! Kernel estimate P3 for Lemma 2.6, (2.15): at comparable cutoffs
`ε ≤ a ≤ 2ε`, `a ≤ 1`, the stationary convolution integrand `cv_ε z` and the sharp
integrand `bandVec K a 1 z` differ by a vector of bounded norm.

Proof: split `cv_ε z` at the scale `a` (F-0's `convolutionVector_split`). The fine
band `(0,a)` has squared norm `≤ log(a/ε) + C ≤ log 2 + C` by P1. On the coarse band
`[a,1)` the difference is the band vector of `ρ_ε(z-·)dx - δ_z`. Its scale
density is `≤ 2L (r_ρ ε)²/s³`, because `1 - C_K(v) ≤ L|v|²` and the mollifier is
supported in `B(z, r_ρ ε)`. Its integral over `s ≥ a` is `≤ L r_ρ² ε²/a²`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Metric
open HigherDimLFPP (IsPairable bandVecM bandFun scaleCov scalePair autoCorr mixInt)
open HigherDimLQGMetric (posM)

namespace PositiveQMetric

/-- Changing the band `[a,b)` to `(a,b)` does not change a band vector. -/
private theorem bandVecM_Ico_eq_Ioo {d : ℕ} {κ : HigherDimLFPP.Rd d → ℝ} (a b : ℝ)
    (μ ν : Measure (HigherDimLFPP.Rd d)) :
    (IsPairable κ (Ico a b) μ ν ↔ IsPairable κ (Ioo a b) μ ν) ∧
      bandVecM κ (Ico a b) μ ν = bandVecM κ (Ioo a b) μ ν := by
  have hae : (bandFun κ (Ico a b) μ - bandFun κ (Ico a b) ν) =ᵐ[volume]
      (bandFun κ (Ioo a b) μ - bandFun κ (Ioo a b) ν) := by
    filter_upwards [HigherDimLFPP.ae_fst_ne (d := d) a] with p hp
    simp only [Pi.sub_apply, HigherDimLFPP.bandFun_apply]
    have hmem : p.1 ∈ Ico a b ↔ p.1 ∈ Ioo a b := by
      simp only [mem_Ico, mem_Ioo]
      exact and_congr_left fun _ => le_iff_lt_or_eq.trans (or_iff_left (Ne.symm hp))
    by_cases h : p.1 ∈ Ioo a b
    · rw [indicator_of_mem h, indicator_of_mem h, indicator_of_mem (hmem.mpr h),
        indicator_of_mem (hmem.mpr h)]
    · rw [indicator_of_notMem h, indicator_of_notMem h,
        indicator_of_notMem (fun h' => h (hmem.mp h')),
        indicator_of_notMem (fun h' => h (hmem.mp h'))]
  have hiff : IsPairable κ (Ico a b) μ ν ↔ IsPairable κ (Ioo a b) μ ν :=
    ⟨fun h => MemLp.ae_eq hae h, fun h => MemLp.ae_eq hae.symm h⟩
  refine ⟨hiff, ?_⟩
  by_cases hp : IsPairable κ (Ioo a b) μ ν
  · rw [HigherDimLFPP.bandVecM_eq_toLp hp, HigherDimLFPP.bandVecM_eq_toLp (hiff.mpr hp)]
    exact MemLp.toLp_congr _ _ hae
  · rw [HigherDimLFPP.bandVecM_of_not hp,
      HigherDimLFPP.bandVecM_of_not (fun h => hp (hiff.mp h))]

/-- P3: at comparable cutoffs the convolution and sharp integrands differ by
a vector of bounded squared norm. -/
theorem convolutionVector_sub_bandVec_norm_sq_le {d : ℕ} [NeZero d] (K : NoiseKernel d)
    (ρ : Mollifier d) :
    ∃ V : ℝ, 0 < V ∧ ∀ a ε : Scale, a.1 ≤ 1 → ε.1 ≤ a.1 → a.1 ≤ 2 * ε.1 → ∀ z : Space d,
      ‖convolutionVector K ⟨1, zero_lt_one⟩ ρ ε z - HigherDimLFPP.bandVec K.1 a.1 1 z‖ ^ 2
        ≤ V := by
  obtain ⟨C₁, hC₁, hP1⟩ := convolutionVector_norm_sq_le K ρ
  obtain ⟨L, hL0, hL⟩ := HigherDimLFPP.exists_one_sub_autoCorr_le K.2
  obtain ⟨rρ, hrρ0, hrρ⟩ : ∃ r : ℝ, 0 < r ∧ ∀ v : Space d, r ≤ ‖v‖ → ρ.1 v = 0 := by
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space d)).1
      ρ.1.hasCompactSupport.isCompact.isBounded
    refine ⟨max r 0 + 1, by positivity, fun v hv => ?_⟩
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have h1 := hr hmem
    rw [mem_closedBall, dist_zero_right] at h1
    linarith [le_max_left r 0]
  let V := 2 * (Real.log 2 + C₁) + 2 * (L * rρ ^ 2) + 1
  have hV : 0 < V := by
    have := Real.log_pos one_lt_two
    positivity
  refine ⟨V, hV, fun a ε ha1 hεa haε z => ?_⟩
  have ha0 : 0 < a.1 := a.2
  have hε0 : 0 < ε.1 := ε.2
  let φ := mollifierTest ρ ε z
  have hφ0 : ∀ y, 0 ≤ φ y := mollifierTest_nonneg ρ ε z
  have hφint : Integrable (fun y => φ y) :=
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hφsupp : ∀ u, φ u ≠ 0 → ‖u - z‖ < ε.1 * rρ := by
    intro u hu
    by_contra hge
    apply hu
    change mollifierTest ρ ε z u = 0
    rw [mollifierTest_apply, hrρ, mul_zero]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε0.le), norm_sub_rev, inv_mul_eq_div,
      le_div_iff₀ hε0]
    linarith
  let μ := posM (φ : Space d → ℝ)
  have hμprob : IsProbabilityMeasure μ := by
    constructor
    change (volume.withDensity fun y => ENNReal.ofReal (φ y)) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hφint (Filter.Eventually.of_forall hφ0)]
    rw [integral_mollifierTest, ENNReal.ofReal_one]
  have hμsupp : ∀ᵐ x ∂μ, ‖x - z‖ ≤ ε.1 * rρ := by
    change ∀ᵐ x ∂(volume.withDensity fun y => ENNReal.ofReal (φ y)), ‖x - z‖ ≤ ε.1 * rρ
    rw [ae_withDensity_iff (f := fun y => ENNReal.ofReal (φ y))
      (ENNReal.measurable_ofReal.comp φ.continuous.measurable)]
    refine Filter.Eventually.of_forall fun x hx => (hφsupp x fun h0 => hx ?_).le
    simp [h0]
  -- the fine band
  have hfine : ‖convolutionVector K a ρ ε z‖ ^ 2 ≤ Real.log 2 + C₁ := by
    refine (hP1 a ε hεa z).trans ?_
    have hlog : Real.log (a.1 / ε.1) ≤ Real.log 2 :=
      Real.log_le_log (div_pos ha0 hε0) ((div_le_iff₀ hε0).mpr (by linarith))
    linarith
  -- the coarse band: vectors
  have hμp : IsPairable K.1 (Ico a.1 1) μ 0 := by
    have h := (KernelBand.wns_isPairable_fine K zero_lt_one φ).mono_set measurableSet_Ico
      (show Ico a.1 1 ⊆ Ioo (0 : ℝ) 1 from fun _ hs => ⟨ha0.trans_le hs.1, hs.2⟩)
    rwa [KernelBand.wns_posM_neg_eq_zero K hφ0] at h
  have hδp : IsPairable K.1 (Ico a.1 1) (Measure.dirac z) 0 :=
    (bandVecM_Ico_eq_Ioo a.1 1 _ _).1.mpr (HigherDimLFPP.isPairable_dirac_zero K.2 ha0 1 z)
  have hcoarse : coarseConvolutionVector K a ρ ε z = bandVecM K.1 (Ico a.1 1) μ 0 := by
    rw [coarseConvolutionVector_eq_bandVecM, KernelBand.wns_posM_neg_eq_zero K hφ0]
  have hsharp : HigherDimLFPP.bandVec K.1 a.1 1 z =
      bandVecM K.1 (Ico a.1 1) (Measure.dirac z) 0 := by
    rw [(bandVecM_Ico_eq_Ioo a.1 1 _ _).2, HigherDimLFPP.bandVecM_dirac_zero]
  have hdiff : coarseConvolutionVector K a ρ ε z - HigherDimLFPP.bandVec K.1 a.1 1 z =
      bandVecM K.1 (Ico a.1 1) μ (Measure.dirac z) := by
    rw [hcoarse, hsharp, HigherDimLFPP.bandVecM_sub hμp hδp]
  -- the coarse band: scale density
  have hC0 : autoCorr K.1 0 = 1 := by
    have h := hL 0
    rw [norm_zero, sq, mul_zero, mul_zero] at h
    linarith [h.1, h.2]
  have hpair_le : ∀ s : ℝ, 0 < s →
      scalePair K.1 s μ (Measure.dirac z) μ (Measure.dirac z) ≤
        2 * (L * (ε.1 * rρ) ^ 2 / s ^ 3) := by
    intro s hs
    have hmass : μ.real univ = (Measure.dirac z).real univ := by
      rw [probReal_univ, probReal_univ]
    rw [HigherDimLFPP.scalePair_eq_mixInt_sub_one K.2 s μ (Measure.dirac z) μ
      (Measure.dirac z) hmass]
    let g : Space d → Space d → ℝ := fun x y => autoCorr K.1 (s⁻¹ • (x - y)) / s - 1 / s
    have hgc : Continuous fun p : Space d × Space d => g p.1 p.2 :=
      (((HigherDimLFPP.continuous_autoCorr K.2).comp
        ((continuous_fst.sub continuous_snd).const_smul s⁻¹)).div_const s).sub continuous_const
    have hg_nonpos : ∀ x y, g x y ≤ 0 := by
      intro x y
      have := HigherDimLFPP.autoCorr_le_one K.2 (s⁻¹ • (x - y))
      simp only [g, sub_nonpos]
      exact div_le_div_of_nonneg_right this hs.le
    have hg_lower : ∀ x y, ‖x - y‖ ≤ ε.1 * rρ → -g x y ≤ L * (ε.1 * rρ) ^ 2 / s ^ 3 := by
      intro x y hxy
      have h := (hL (s⁻¹ • (x - y))).2
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le)] at h
      have hneg : -g x y = (1 - autoCorr K.1 (s⁻¹ • (x - y))) / s := by
        simp only [g]; ring
      rw [hneg, div_le_iff₀ hs]
      calc 1 - autoCorr K.1 (s⁻¹ • (x - y)) ≤ L * (s⁻¹ * ‖x - y‖) ^ 2 := h
        _ ≤ L * (s⁻¹ * (ε.1 * rρ)) ^ 2 := by gcongr
        _ = L * (ε.1 * rρ) ^ 2 / s ^ 3 * s := by field_simp
    have hgb : ∀ x y, |g x y| ≤ 2 / s := by
      intro x y
      have h1 := HigherDimLFPP.abs_autoCorr_le_one K.2 (s⁻¹ • (x - y))
      simp only [g]
      rw [← sub_div, abs_div, abs_of_pos hs, div_le_div_iff_of_pos_right hs]
      calc |autoCorr K.1 (s⁻¹ • (x - y)) - 1| ≤ |autoCorr K.1 (s⁻¹ • (x - y))| + |1| :=
            abs_sub _ _
        _ ≤ 2 := by rw [abs_one]; linarith
    -- the four terms of `mixInt`
    simp only [mixInt]
    have hT1 : ∫ p, g p.1 p.2 ∂(μ.prod μ) ≤ 0 :=
      integral_nonpos fun p => hg_nonpos p.1 p.2
    have hT2 : -∫ p, g p.1 p.2 ∂(μ.prod (Measure.dirac z)) ≤ L * (ε.1 * rρ) ^ 2 / s ^ 3 := by
      rw [Measure.prod_dirac, integral_map (by fun_prop) hgc.aestronglyMeasurable,
        ← integral_neg]
      have hint : Integrable (fun x => -g x z) μ := by
        have hc : Continuous fun x => -g x z :=
          (hgc.comp (continuous_id.prodMk continuous_const)).neg
        refine Integrable.of_bound hc.aestronglyMeasurable (2 / s)
          (Filter.Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_neg]
        exact hgb x z
      calc ∫ x, -g x z ∂μ ≤ ∫ _x, L * (ε.1 * rρ) ^ 2 / s ^ 3 ∂μ :=
            integral_mono_ae hint (integrable_const _)
              (hμsupp.mono fun x hx => hg_lower x z hx)
        _ = L * (ε.1 * rρ) ^ 2 / s ^ 3 := by rw [integral_const, probReal_univ, one_smul]
    have hT3 : -∫ p, g p.1 p.2 ∂((Measure.dirac z).prod μ) ≤ L * (ε.1 * rρ) ^ 2 / s ^ 3 := by
      rw [Measure.dirac_prod, integral_map (by fun_prop) hgc.aestronglyMeasurable,
        ← integral_neg]
      have hint : Integrable (fun y => -g z y) μ := by
        have hc : Continuous fun y => -g z y :=
          (hgc.comp (continuous_const.prodMk continuous_id)).neg
        refine Integrable.of_bound hc.aestronglyMeasurable (2 / s)
          (Filter.Eventually.of_forall fun y => ?_)
        rw [Real.norm_eq_abs, abs_neg]
        exact hgb z y
      calc ∫ y, -g z y ∂μ ≤ ∫ _y, L * (ε.1 * rρ) ^ 2 / s ^ 3 ∂μ :=
            integral_mono_ae hint (integrable_const _)
              (hμsupp.mono fun y hy => hg_lower z y (by rw [norm_sub_rev]; exact hy))
        _ = L * (ε.1 * rρ) ^ 2 / s ^ 3 := by rw [integral_const, probReal_univ, one_smul]
    have hT4 : ∫ p, g p.1 p.2 ∂((Measure.dirac z).prod (Measure.dirac z)) = 0 := by
      rw [Measure.dirac_prod_dirac, integral_dirac]
      simp only [g, sub_self, smul_zero, hC0, sub_self]
    change ∫ p, g p.1 p.2 ∂(μ.prod μ) - ∫ p, g p.1 p.2 ∂(μ.prod (Measure.dirac z)) -
        ∫ p, g p.1 p.2 ∂((Measure.dirac z).prod μ) +
        ∫ p, g p.1 p.2 ∂((Measure.dirac z).prod (Measure.dirac z)) ≤ _
    rw [hT4]
    linarith
  have hμδp : IsPairable K.1 (Ico a.1 1) μ (Measure.dirac z) := hμp.of_zero hδp
  have hcoarse_norm : ‖bandVecM K.1 (Ico a.1 1) μ (Measure.dirac z)‖ ^ 2 ≤ L * rρ ^ 2 := by
    rw [← HigherDimLFPP.scaleCov_self, HigherDimLFPP.scaleCov_eq_integral K.2
      measurableSet_Ico (fun s hs => ha0.trans_le hs.1) hμδp hμδp]
    have hg := HigherDimLFPP.integrableOn_scalePair K.2 measurableSet_Ico
      (fun s hs => ha0.trans_le hs.1) hμδp hμδp
    have hint : IntegrableOn (fun s : ℝ => 2 * (L * (ε.1 * rρ) ^ 2) * s ^ (-3 : ℤ))
        (Ico a.1 1) := by
      refine (ContinuousOn.integrableOn_Icc (a := a.1) (b := 1) ?_).mono_set
        Ico_subset_Icc_self
      exact continuousOn_const.mul (continuousOn_id.zpow₀ _ fun s hs =>
        Or.inl (ha0.trans_le hs.1).ne')
    calc ∫ s in Ico a.1 1, scalePair K.1 s μ (Measure.dirac z) μ (Measure.dirac z)
        ≤ ∫ s in Ico a.1 1, 2 * (L * (ε.1 * rρ) ^ 2) * s ^ (-3 : ℤ) := by
          refine setIntegral_mono_on hg hint measurableSet_Ico fun s hs => ?_
          have hs0 : 0 < s := ha0.trans_le hs.1
          refine (hpair_le s hs0).trans (le_of_eq ?_)
          rw [zpow_neg, zpow_ofNat]
          ring
      _ = 2 * (L * (ε.1 * rρ) ^ 2) * (((a.1 ^ 2)⁻¹ - 1) / 2) := by
          rw [integral_const_mul, integral_Ico_eq_integral_Ioo,
            ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha1,
            integral_zpow (Or.inr ⟨by norm_num, by
              rw [Set.uIcc_of_le ha1]; exact fun h0 => absurd h0.1 (not_le.2 ha0)⟩)]
          rw [show ((-3 : ℤ) + 1) = -2 by norm_num, one_zpow, zpow_neg, zpow_ofNat]
          push_cast
          ring
      _ ≤ L * rρ ^ 2 := by
          have hεa2 : ε.1 ^ 2 ≤ a.1 ^ 2 := pow_le_pow_left₀ hε0.le hεa 2
          have hq : ε.1 ^ 2 * (a.1 ^ 2)⁻¹ ≤ 1 := by
            rw [← div_eq_mul_inv, div_le_one (by positivity)]
            exact hεa2
          have hLr : 0 ≤ L * rρ ^ 2 := by positivity
          have hq0 : 0 ≤ ε.1 ^ 2 * (a.1 ^ 2)⁻¹ := by positivity
          calc 2 * (L * (ε.1 * rρ) ^ 2) * (((a.1 ^ 2)⁻¹ - 1) / 2)
              ≤ 2 * (L * (ε.1 * rρ) ^ 2) * ((a.1 ^ 2)⁻¹ / 2) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                linarith
            _ = L * rρ ^ 2 * (ε.1 ^ 2 * (a.1 ^ 2)⁻¹) := by ring
            _ ≤ L * rρ ^ 2 * 1 := mul_le_mul_of_nonneg_left hq hLr
            _ = L * rρ ^ 2 := mul_one _
  -- assemble
  have hsplit := convolutionVector_split K a ha1 ρ ε z
  have hid : convolutionVector K ⟨1, zero_lt_one⟩ ρ ε z - HigherDimLFPP.bandVec K.1 a.1 1 z =
      bandVecM K.1 (Ico a.1 1) μ (Measure.dirac z) + convolutionVector K a ρ ε z := by
    rw [hsplit, ← hdiff]
    abel
  rw [hid]
  have hsq : ∀ x y : WhiteNoiseIndex d, ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    intro x y
    nlinarith [norm_add_le x y, norm_nonneg (x + y), sq_nonneg (‖x‖ - ‖y‖),
      norm_nonneg x, norm_nonneg y]
  refine (hsq _ _).trans ?_
  dsimp [V]
  linarith

end PositiveQMetric

#print axioms PositiveQMetric.convolutionVector_sub_bandVec_norm_sq_le
