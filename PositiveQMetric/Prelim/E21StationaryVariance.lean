import PositiveQMetric.Field.Stationary
import HigherDimLFPP.Field.VarBounds

/-! Kernel estimate P1 for the stationary convolution field (Lemma 2.5/2.6):
the white-noise integrand of the band `(0,b)` of `H_{0,∞} * ρ_ε(z)` has squared
norm at most `log(b/ε) + C`, uniformly in `0 < ε ≤ b` and in `z`. For `b = 1`
this is the field `X_t`, with variance `log(1/ε) + O(1)`.

Proof: `‖·‖² = ∫_0^b scalePair(s) ds`. Since `|C_K| ≤ 1` and `ρ_ε dz` is a
probability measure, `scalePair(s) ≤ 1/s`. Since `C_K` vanishes off the ball
of radius `2 r_K` and `ρ_ε ≤ ε^{-d} sup ρ`, `scalePair(s) ≤ B ε^{-d} s^{d-1}`.
Integrate the second bound below `ε` and the first above `ε`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Metric
open HigherDimLFPP (IsPairable bandVecM scaleCov scalePair autoCorr)
open HigherDimLQGMetric (posM)

namespace PositiveQMetric

/-- P1: the convolution integrand of the band `(0,b)` at mollifier scale
`ε ≤ b` has variance at most `log(b/ε) + C`. -/
theorem convolutionVector_norm_sq_le {d : ℕ} [NeZero d] (K : NoiseKernel d)
    (ρ : Mollifier d) :
    ∃ C : ℝ, 0 < C ∧ ∀ b ε : Scale, ε.1 ≤ b.1 → ∀ z : Space d,
      ‖convolutionVector K b ρ ε z‖ ^ 2 ≤ Real.log (b.1 / ε.1) + C := by
  obtain ⟨rK, hrK0, hrK⟩ := K.2.exists_radius
  obtain ⟨Mρ, hMρ⟩ := ρ.1.continuous.bounded_above_of_compact_support ρ.1.hasCompactSupport
  have hMρ0 : 0 ≤ Mρ := (norm_nonneg _).trans (hMρ 0)
  let ωd := (volume : Measure (Space d)).real (ball 0 1)
  have hωd : 0 ≤ ωd := measureReal_nonneg
  have hd1 : 1 ≤ d := NeZero.one_le
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
  let B := Mρ * ωd * (2 * rK) ^ d
  have hB : 0 ≤ B := by positivity
  let C := B / d + 1
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun b ε hε1 z => ?_⟩
  have hb0 : 0 < b.1 := b.2
  have hε0 : 0 < ε.1 := ε.2
  let φ := mollifierTest ρ ε z
  have hφ0 : ∀ y, 0 ≤ φ y := mollifierTest_nonneg ρ ε z
  have hφM : ∀ y, φ y ≤ (ε.1 ^ d)⁻¹ * Mρ := by
    intro y
    rw [mollifierTest_apply]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (pow_nonneg hε0.le _))
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ hMρ _)
  let μ := posM (φ : Space d → ℝ)
  have hφint : Integrable (fun y => φ y) := φ.continuous.integrable_of_hasCompactSupport
    φ.hasCompactSupport
  have hμprob : IsProbabilityMeasure μ := by
    constructor
    change (volume.withDensity fun y => ENNReal.ofReal (φ y)) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hφint (Filter.Eventually.of_forall hφ0)]
    rw [integral_mollifierTest, ENNReal.ofReal_one]
  have hvec : convolutionVector K b ρ ε z = bandVecM K.1 (Ioo 0 b.1) μ 0 := by
    rw [convolutionVector_eq_wnsFine, KernelBand.wnsFine, KernelBand.wns_posM_neg_eq_zero K hφ0]
  have hpair : IsPairable K.1 (Ioo 0 b.1) μ 0 := by
    have h := KernelBand.wns_isPairable_fine K b.2 φ
    rwa [KernelBand.wns_posM_neg_eq_zero K hφ0] at h
  -- ball-mass bound for `μ`
  have hball : ∀ (a : Space d) {r : ℝ}, 0 ≤ r →
      μ.real (closedBall a r) ≤ (ε.1 ^ d)⁻¹ * Mρ * (r ^ d * ωd) := by
    intro a r hr
    have hvol : (volume : Measure (Space d)) (closedBall a r) =
        ENNReal.ofReal (r ^ d * ωd) := by
      rw [Measure.addHaar_closedBall volume a hr, finrank_euclideanSpace_fin,
        ENNReal.ofReal_mul (pow_nonneg hr _)]
      congr 1
      exact (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
    have hle : μ (closedBall a r) ≤
        ENNReal.ofReal ((ε.1 ^ d)⁻¹ * Mρ * (r ^ d * ωd)) := by
      change (volume.withDensity fun y => ENNReal.ofReal (φ y)) (closedBall a r) ≤ _
      rw [withDensity_apply _ measurableSet_closedBall]
      calc ∫⁻ y in closedBall a r, ENNReal.ofReal (φ y)
          ≤ ∫⁻ _y in closedBall a r, ENNReal.ofReal ((ε.1 ^ d)⁻¹ * Mρ) :=
            lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hφM y)
        _ = ENNReal.ofReal ((ε.1 ^ d)⁻¹ * Mρ) * volume (closedBall a r) := by
            rw [setLIntegral_const]
        _ = _ := by
            rw [hvol, ← ENNReal.ofReal_mul (by positivity), mul_assoc]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle
  -- the two scale-density bounds
  have hpair_le_inv : ∀ s : ℝ, 0 < s → scalePair K.1 s μ 0 μ 0 ≤ s⁻¹ := by
    intro s hs
    rw [HigherDimLFPP.scalePair_zero]
    calc ∫ p, autoCorr K.1 (s⁻¹ • (p.1 - p.2)) / s ∂(μ.prod μ)
        ≤ ∫ _p, s⁻¹ ∂(μ.prod μ) :=
          integral_mono (HigherDimLFPP.integrable_autoCorr_div K.2 s μ μ)
            (integrable_const _) fun p => by
              rw [div_eq_mul_inv]
              have := HigherDimLFPP.autoCorr_le_one K.2 (s⁻¹ • (p.1 - p.2))
              nlinarith [inv_pos.mpr hs]
      _ = s⁻¹ := by rw [integral_const, probReal_univ, one_smul]
  have hpair_le_pow : ∀ s : ℝ, 0 < s →
      scalePair K.1 s μ 0 μ 0 ≤ (ε.1 ^ d)⁻¹ * B * s ^ (d - 1) := by
    intro s hs
    rw [HigherDimLFPP.scalePair_zero, integral_prod _
      (HigherDimLFPP.integrable_autoCorr_div K.2 s μ μ)]
    have hin : ∀ x : Space d, ∫ w, autoCorr K.1 (s⁻¹ • (x - w)) / s ∂μ ≤
        (ε.1 ^ d)⁻¹ * B * s ^ (d - 1) := by
      intro x
      have hpt : ∀ w, autoCorr K.1 (s⁻¹ • (x - w)) / s ≤
          (closedBall x (2 * rK * s)).indicator (fun _ => s⁻¹) w := by
        intro w
        by_cases hw : w ∈ closedBall x (2 * rK * s)
        · rw [indicator_of_mem hw, div_eq_mul_inv]
          have := HigherDimLFPP.autoCorr_le_one K.2 (s⁻¹ • (x - w))
          nlinarith [inv_pos.mpr hs]
        · rw [indicator_of_notMem hw]
          rw [mem_closedBall, dist_eq_norm, not_le] at hw
          have h2 : 2 * rK ≤ ‖s⁻¹ • (x - w)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), norm_sub_rev,
              inv_mul_eq_div, le_div_iff₀ hs]
            exact hw.le
          rw [HigherDimLFPP.autoCorr_eq_zero_of_two_mul_le hrK h2, zero_div]
      have hi1 : Integrable (fun w => autoCorr K.1 (s⁻¹ • (x - w)) / s) μ := by
        refine Integrable.of_bound (((HigherDimLFPP.continuous_autoCorr K.2).comp
          ((continuous_const.sub continuous_id).const_smul s⁻¹)).div_const s).aestronglyMeasurable
          |s⁻¹| (Filter.Eventually.of_forall fun w => ?_)
        rw [Real.norm_eq_abs, abs_div, div_eq_mul_inv, abs_inv]
        calc |autoCorr K.1 (s⁻¹ • (x - w))| * |s|⁻¹ ≤ 1 * |s|⁻¹ :=
              mul_le_mul_of_nonneg_right (HigherDimLFPP.abs_autoCorr_le_one K.2 _)
                (inv_nonneg.2 (abs_nonneg s))
          _ = |s|⁻¹ := one_mul _
      have hi2 : Integrable ((closedBall x (2 * rK * s)).indicator fun _ => s⁻¹) μ :=
        (integrable_indicator_iff measurableSet_closedBall).2 (integrable_const _).integrableOn
      have hpow : s⁻¹ * ((2 * rK * s) ^ d) = (2 * rK) ^ d * s ^ (d - 1) := by
        have hsd : s ^ d = s * s ^ (d - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hd1]
        rw [mul_pow, hsd]
        field_simp
      calc ∫ w, autoCorr K.1 (s⁻¹ • (x - w)) / s ∂μ
          ≤ ∫ w, (closedBall x (2 * rK * s)).indicator (fun _ => s⁻¹) w ∂μ :=
            integral_mono hi1 hi2 hpt
        _ = s⁻¹ * μ.real (closedBall x (2 * rK * s)) := by
            rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_comm]
        _ ≤ s⁻¹ * ((ε.1 ^ d)⁻¹ * Mρ * ((2 * rK * s) ^ d * ωd)) :=
            mul_le_mul_of_nonneg_left (hball x (by positivity)) (inv_nonneg.2 hs.le)
        _ = (ε.1 ^ d)⁻¹ * B * s ^ (d - 1) := by
            have : s⁻¹ * ((ε.1 ^ d)⁻¹ * Mρ * ((2 * rK * s) ^ d * ωd)) =
                (ε.1 ^ d)⁻¹ * Mρ * ωd * (s⁻¹ * ((2 * rK * s) ^ d)) := by ring
            rw [this, hpow]
            dsimp [B]
            ring
    calc ∫ x, ∫ w, autoCorr K.1 (s⁻¹ • ((x, w).1 - (x, w).2)) / s ∂μ ∂μ
        ≤ ∫ _x, (ε.1 ^ d)⁻¹ * B * s ^ (d - 1) ∂μ :=
          integral_mono (HigherDimLFPP.integrable_autoCorr_div K.2 s μ μ).integral_prod_left
            (integrable_const _) hin
      _ = (ε.1 ^ d)⁻¹ * B * s ^ (d - 1) := by rw [integral_const, probReal_univ, one_smul]
  -- integrate over the scales
  rw [hvec, ← HigherDimLFPP.scaleCov_self, HigherDimLFPP.scaleCov_eq_integral K.2
    measurableSet_Ioo Ioo_subset_Ioi_self hpair hpair]
  have hg := HigherDimLFPP.integrableOn_scalePair K.2 measurableSet_Ioo Ioo_subset_Ioi_self
    hpair hpair
  have hsplit : Ioo (0 : ℝ) b.1 = Ioo 0 ε.1 ∪ Ico ε.1 b.1 :=
    (Ioo_union_Ico_eq_Ioo hε0 hε1).symm
  have hdisj : Disjoint (Ioo (0 : ℝ) ε.1) (Ico ε.1 b.1) := by
    rw [Set.disjoint_left]
    intro s hs hs'
    exact (not_le.2 hs.2) hs'.1
  rw [hsplit, setIntegral_union hdisj measurableSet_Ico
    (hg.mono_set (hsplit ▸ subset_union_left)) (hg.mono_set (hsplit ▸ subset_union_right))]
  -- below the mollifier scale
  have hlow : ∫ s in Ioo 0 ε.1, scalePair K.1 s μ 0 μ 0 ≤ B / d := by
    have hint : IntegrableOn (fun s : ℝ => (ε.1 ^ d)⁻¹ * B * s ^ (d - 1)) (Ioo 0 ε.1) :=
      ((continuous_const.mul (continuous_pow _)).integrableOn_Icc (a := 0) (b := ε.1)).mono_set
        Ioo_subset_Icc_self
    calc ∫ s in Ioo 0 ε.1, scalePair K.1 s μ 0 μ 0
        ≤ ∫ s in Ioo 0 ε.1, (ε.1 ^ d)⁻¹ * B * s ^ (d - 1) :=
          setIntegral_mono_on (hg.mono_set (hsplit ▸ subset_union_left)) hint
            measurableSet_Ioo fun s hs => hpair_le_pow s hs.1
      _ = (ε.1 ^ d)⁻¹ * B * ∫ s in Ioo 0 ε.1, s ^ (d - 1) := integral_const_mul _ _
      _ = B / d := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hε0.le,
            integral_pow]
          have hcast : ((d - 1 : ℕ) : ℝ) + 1 = d := by
            rw [Nat.cast_sub hd1]
            push_cast
            ring
          rw [hcast, Nat.sub_add_cancel hd1, zero_pow (NeZero.ne d), sub_zero]
          have hεd : ε.1 ^ d ≠ 0 := pow_ne_zero _ hε0.ne'
          field_simp
  -- above the mollifier scale
  have hhigh : ∫ s in Ico ε.1 b.1, scalePair K.1 s μ 0 μ 0 ≤ Real.log (b.1 / ε.1) := by
    have hint : IntegrableOn (fun s : ℝ => s⁻¹) (Ico ε.1 b.1) :=
      (ContinuousOn.integrableOn_Icc (continuousOn_inv₀.mono fun s hs =>
        (lt_of_lt_of_le hε0 hs.1).ne')).mono_set Ico_subset_Icc_self
    calc ∫ s in Ico ε.1 b.1, scalePair K.1 s μ 0 μ 0
        ≤ ∫ s in Ico ε.1 b.1, s⁻¹ :=
          setIntegral_mono_on (hg.mono_set (hsplit ▸ subset_union_right)) hint
            measurableSet_Ico fun s hs => hpair_le_inv s (lt_of_lt_of_le hε0 hs.1)
      _ = Real.log (b.1 / ε.1) := by
          rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hε1, integral_inv_of_pos hε0 hb0]
  have : B / d ≤ C := by dsimp [C]; linarith
  linarith

end PositiveQMetric

#print axioms PositiveQMetric.convolutionVector_norm_sq_le
