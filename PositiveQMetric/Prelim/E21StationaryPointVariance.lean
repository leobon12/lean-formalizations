import PositiveQMetric.Prelim.E21StationaryVariance
import PositiveQMetric.Field.StationarySplit

/-! The stationary point variance `Var X_t(x) = t log 2 + O(1)`, uniformly in
`t ≥ 0` and `x`. This is the literal body of `StationaryPointVarianceInput`
(`PositiveQMetric/S04/Inputs.lean`), stated for the white-noise integrand
`convolutionVector`; by the white-noise isometry this is the variance.

Upper bound: P1 (`convolutionVector_norm_sq_le`). Lower bound: the coarse band
`[ε,1)` is orthogonal to the fine band, and its scale density is at least
`1/s - L(2 r_ρ ε)²/s³`, because `1 - C_K(v) ≤ L|v|²` and the mollifier is
supported in `B(x, r_ρ ε)`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Metric
open scoped RealInnerProductSpace NNReal
open HigherDimLFPP (IsPairable bandVecM scaleCov scalePair autoCorr)
open HigherDimLQGMetric (posM)

namespace PositiveQMetric

/-- `Var X_t(x) = t log 2 + O(1)` for the stationary convolution field. -/
theorem stationary_point_variance {d : ℕ} [NeZero d] (K : NoiseKernel d) (ρ : Mollifier d) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, ∀ x : Space d,
      |‖convolutionVector K ⟨1, zero_lt_one⟩ ρ (dyadicScale t) x‖ ^ 2 -
        (t : ℝ) * Real.log 2| ≤ C := by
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
  let C := C₁ + L * (2 * rρ) ^ 2 + 1
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun t z => ?_⟩
  let ε := dyadicScale t
  have hε0 : 0 < ε.1 := ε.2
  have hε1 : ε.1 ≤ 1 := dyadicScale_le_one t
  have hlog : Real.log (1 / ε.1) = (t : ℝ) * Real.log 2 := log_inv_dyadicScale t
  -- upper bound
  have hup : ‖convolutionVector K ⟨1, zero_lt_one⟩ ρ ε z‖ ^ 2 ≤ (t : ℝ) * Real.log 2 + C₁ := by
    have h := hP1 ⟨1, zero_lt_one⟩ ε hε1 z
    rwa [hlog] at h
  -- lower bound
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
  have hμsupp : ∀ᵐ y ∂μ, ‖y - z‖ ≤ ε.1 * rρ := by
    change ∀ᵐ y ∂(volume.withDensity fun y => ENNReal.ofReal (φ y)), ‖y - z‖ ≤ ε.1 * rρ
    rw [ae_withDensity_iff (f := fun y => ENNReal.ofReal (φ y))
      (ENNReal.measurable_ofReal.comp φ.continuous.measurable)]
    refine Filter.Eventually.of_forall fun y hy => (hφsupp y fun h0 => hy ?_).le
    simp [h0]
  have hμp : IsPairable K.1 (Ico ε.1 1) μ 0 := by
    have h := (KernelBand.wns_isPairable_fine K zero_lt_one φ).mono_set measurableSet_Ico
      (show Ico ε.1 1 ⊆ Ioo (0 : ℝ) 1 from fun _ hs => ⟨hε0.trans_le hs.1, hs.2⟩)
    rwa [KernelBand.wns_posM_neg_eq_zero K hφ0] at h
  have hcoarse : coarseConvolutionVector K ε ρ ε z = bandVecM K.1 (Ico ε.1 1) μ 0 := by
    rw [coarseConvolutionVector_eq_bandVecM, KernelBand.wns_posM_neg_eq_zero K hφ0]
  have horth : ⟪coarseConvolutionVector K ε ρ ε z, convolutionVector K ε ρ ε z⟫ = 0 := by
    rw [coarseConvolutionVector_eq_bandVecM, convolutionVector_eq_wnsFine, KernelBand.wnsFine]
    apply HigherDimLFPP.inner_bandVecM_eq_zero_of_disjoint
    rw [Set.disjoint_left]
    intro s hs hs'
    exact (not_lt.2 hs.1) hs'.2
  have hsplit := convolutionVector_split K ε hε1 ρ ε z
  have hge_coarse : ‖coarseConvolutionVector K ε ρ ε z‖ ^ 2 ≤
      ‖convolutionVector K ⟨1, zero_lt_one⟩ ρ ε z‖ ^ 2 := by
    have horth' : ⟪convolutionVector K ε ρ ε z, coarseConvolutionVector K ε ρ ε z⟫ = 0 := by
      rw [real_inner_comm]; exact horth
    rw [hsplit, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_add_left,
      inner_add_right, inner_add_right, horth, horth']
    have := real_inner_self_nonneg (x := convolutionVector K ε ρ ε z)
    linarith
  -- the coarse scale density from below
  have hpair_ge : ∀ s : ℝ, 0 < s →
      s⁻¹ - L * (2 * (ε.1 * rρ)) ^ 2 / s ^ 3 ≤ scalePair K.1 s μ 0 μ 0 := by
    intro s hs
    rw [HigherDimLFPP.scalePair_zero]
    have hae : ∀ᵐ p ∂(μ.prod μ), ‖p.1 - p.2‖ ≤ 2 * (ε.1 * rρ) := by
      have h1 : ∀ᵐ p ∂(μ.prod μ), ‖p.1 - z‖ ≤ ε.1 * rρ :=
        Measure.quasiMeasurePreserving_fst.ae hμsupp
      have h2 : ∀ᵐ p ∂(μ.prod μ), ‖p.2 - z‖ ≤ ε.1 * rρ :=
        Measure.quasiMeasurePreserving_snd.ae hμsupp
      filter_upwards [h1, h2] with p hp1 hp2
      calc ‖p.1 - p.2‖ = ‖(p.1 - z) - (p.2 - z)‖ := by rw [sub_sub_sub_cancel_right]
        _ ≤ ‖p.1 - z‖ + ‖p.2 - z‖ := norm_sub_le _ _
        _ ≤ 2 * (ε.1 * rρ) := by linarith
    calc s⁻¹ - L * (2 * (ε.1 * rρ)) ^ 2 / s ^ 3
        = ∫ _p, (s⁻¹ - L * (2 * (ε.1 * rρ)) ^ 2 / s ^ 3) ∂(μ.prod μ) := by
          rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ p, autoCorr K.1 (s⁻¹ • (p.1 - p.2)) / s ∂(μ.prod μ) := by
          refine integral_mono_ae (integrable_const _)
            (HigherDimLFPP.integrable_autoCorr_div K.2 s μ μ) (hae.mono fun p hp => ?_)
          have h := (hL (s⁻¹ • (p.1 - p.2))).2
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le)] at h
          have h3 : L * (s⁻¹ * ‖p.1 - p.2‖) ^ 2 ≤ L * (s⁻¹ * (2 * (ε.1 * rρ))) ^ 2 := by
            gcongr
          have h4 : L * (s⁻¹ * (2 * (ε.1 * rρ))) ^ 2 = L * (2 * (ε.1 * rρ)) ^ 2 / s ^ 3 * s := by
            field_simp
          have h5 : 1 - L * (2 * (ε.1 * rρ)) ^ 2 / s ^ 3 * s ≤
              autoCorr K.1 (s⁻¹ • (p.1 - p.2)) := by linarith
          have h6 : (1 - L * (2 * (ε.1 * rρ)) ^ 2 / s ^ 3 * s) / s ≤
              autoCorr K.1 (s⁻¹ • (p.1 - p.2)) / s := div_le_div_of_nonneg_right h5 hs.le
          calc s⁻¹ - L * (2 * (ε.1 * rρ)) ^ 2 / s ^ 3
              = (1 - L * (2 * (ε.1 * rρ)) ^ 2 / s ^ 3 * s) / s := by field_simp
            _ ≤ _ := h6
  have hcoarse_ge : Real.log (1 / ε.1) - L * (2 * rρ) ^ 2 ≤
      ‖coarseConvolutionVector K ε ρ ε z‖ ^ 2 := by
    rw [hcoarse, ← HigherDimLFPP.scaleCov_self, HigherDimLFPP.scaleCov_eq_integral K.2
      measurableSet_Ico (fun s hs => hε0.trans_le hs.1) hμp hμp]
    have hg := HigherDimLFPP.integrableOn_scalePair K.2 measurableSet_Ico
      (fun s hs => hε0.trans_le hs.1) hμp hμp
    have hcont : ContinuousOn (fun s : ℝ => s⁻¹ - L * (2 * (ε.1 * rρ)) ^ 2 * s ^ (-3 : ℤ))
        (Icc ε.1 1) := by
      have hne : ∀ s ∈ Icc ε.1 1, s ≠ 0 := fun s hs => (hε0.trans_le hs.1).ne'
      exact (continuousOn_inv₀.mono fun s hs => hne s hs).sub
        (continuousOn_const.mul (continuousOn_id.zpow₀ _ fun s hs => Or.inl (hne s hs)))
    have hint : IntegrableOn (fun s : ℝ => s⁻¹ - L * (2 * (ε.1 * rρ)) ^ 2 * s ^ (-3 : ℤ))
        (Ico ε.1 1) := (hcont.integrableOn_Icc).mono_set Ico_subset_Icc_self
    have hval : ∫ s in Ico ε.1 1, (s⁻¹ - L * (2 * (ε.1 * rρ)) ^ 2 * s ^ (-3 : ℤ)) =
        Real.log (1 / ε.1) - L * (2 * (ε.1 * rρ)) ^ 2 * (((ε.1 ^ 2)⁻¹ - 1) / 2) := by
      rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hε1]
      have hi1 : IntervalIntegrable (fun s : ℝ => s⁻¹) volume ε.1 1 :=
        intervalIntegral.intervalIntegrable_inv (fun s hs => by
          rw [Set.uIcc_of_le hε1] at hs; exact (hε0.trans_le hs.1).ne')
          (continuousOn_id)
      have hi2 : IntervalIntegrable (fun s : ℝ => L * (2 * (ε.1 * rρ)) ^ 2 * s ^ (-3 : ℤ))
          volume ε.1 1 := by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hε1]
        exact continuousOn_const.mul (continuousOn_id.zpow₀ _ fun s hs =>
          Or.inl (hε0.trans_le hs.1).ne')
      rw [intervalIntegral.integral_sub hi1 hi2, integral_inv_of_pos hε0 one_pos,
        intervalIntegral.integral_const_mul,
        integral_zpow (Or.inr ⟨by norm_num, by
          rw [Set.uIcc_of_le hε1]; exact fun h0 => absurd h0.1 (not_le.2 hε0)⟩)]
      rw [show ((-3 : ℤ) + 1) = -2 by norm_num, one_zpow, zpow_neg, zpow_ofNat]
      push_cast
      ring
    have hmono : ∫ s in Ico ε.1 1, (s⁻¹ - L * (2 * (ε.1 * rρ)) ^ 2 * s ^ (-3 : ℤ)) ≤
        ∫ s in Ico ε.1 1, scalePair K.1 s μ 0 μ 0 := by
      refine setIntegral_mono_on hint hg measurableSet_Ico fun s hs => ?_
      have hs0 : 0 < s := hε0.trans_le hs.1
      refine le_trans (le_of_eq ?_) (hpair_ge s hs0)
      rw [zpow_neg, zpow_ofNat]
      ring
    have hrest : L * (2 * (ε.1 * rρ)) ^ 2 * (((ε.1 ^ 2)⁻¹ - 1) / 2) ≤ L * (2 * rρ) ^ 2 := by
      have heq : L * (2 * (ε.1 * rρ)) ^ 2 * ((ε.1 ^ 2)⁻¹ / 2) = L * (2 * rρ) ^ 2 / 2 := by
        field_simp
      have hle : L * (2 * (ε.1 * rρ)) ^ 2 * (((ε.1 ^ 2)⁻¹ - 1) / 2) ≤
          L * (2 * (ε.1 * rρ)) ^ 2 * ((ε.1 ^ 2)⁻¹ / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have : 0 ≤ L * (2 * rρ) ^ 2 := by positivity
      linarith
    linarith
  have hdown : (t : ℝ) * Real.log 2 - L * (2 * rρ) ^ 2 ≤
      ‖convolutionVector K ⟨1, zero_lt_one⟩ ρ ε z‖ ^ 2 := by
    rw [← hlog]
    exact hcoarse_ge.trans hge_coarse
  rw [abs_le]
  constructor <;> dsimp [C] <;> nlinarith [sq_nonneg rρ]

end PositiveQMetric

#print axioms PositiveQMetric.stationary_point_variance
