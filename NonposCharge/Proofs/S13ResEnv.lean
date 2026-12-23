import NonposCharge.Proofs.S13ResKer

/-!
# The envelope `env K` is in `L²` (for Lemma 13.1)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP (scaleKernel)
open scoped ENNReal

namespace NonposCharge.Proofs.S13Res

variable {d : ℕ} (K : NoiseKernel d)

/-! ### The envelope is in `L²` -/

/-- The variance of the coarse field grows slowly. -/
theorem exists_norm_coarseVector_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Space d,
    ‖coarseVector K ⟨1, zero_lt_one⟩ z‖ ^ 2 ≤ C * (1 + ‖z‖) ^ (1 / 4 : ℝ) := by
  obtain ⟨L, hL0, hL⟩ := kernelCovariance_quadraticBound K
  set M := max 1 L
  have hM : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
  have hA : ∀ v : Space d, 1 - kernelCovariance K v ≤ M * ‖v‖ ^ (1 / 4 : ℝ) := by
    intro v
    rcases le_total ‖v‖ 1 with h | h
    · refine (hL v).2.trans (mul_le_mul (le_max_right _ _) ?_ (by positivity) hM)
      rw [← Real.rpow_natCast]
      rcases (norm_nonneg v).eq_or_lt with h0 | h0
      · rw [← h0, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
      · exact Real.rpow_le_rpow_of_exponent_ge h0 h (by norm_num)
    · have h1 : 1 - kernelCovariance K v ≤ 1 := by linarith [HigherDimLFPP.autoCorr_nonneg K.2 v]
      have h2 : 1 ≤ ‖v‖ ^ (1 / 4 : ℝ) := Real.one_le_rpow h (by norm_num)
      nlinarith [le_max_left 1 L]
  refine ⟨8 * M, by positivity, fun z => ?_⟩
  have hS0 : Ici (1 : ℝ) ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le zero_lt_one (mem_Ici.1 ht)
  have hp := coarse_pairable K ⟨1, zero_lt_one⟩ z 0
  have hbound : ∀ t ∈ Ici (1 : ℝ), HigherDimLFPP.scalePair K.1 t (Measure.dirac z)
      (Measure.dirac 0) (Measure.dirac z) (Measure.dirac 0) ≤ 2 * M * ‖z‖ ^ (1 / 4 : ℝ) * t ^ (-(5 / 4) : ℝ) := by
    intro t ht
    have ht0 : 0 < t := hS0 ht
    rw [scalePair_dirac, sub_zero]
    have h1 := hA (t⁻¹ • z)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht0.le), Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow ht0.le] at h1
    have h2 : t ^ (-(5 / 4) : ℝ) = (t ^ (1 / 4 : ℝ))⁻¹ * t⁻¹ := by
      rw [← Real.rpow_neg ht0.le, ← Real.rpow_neg_one, ← Real.rpow_add ht0]; norm_num
    rw [h2, div_eq_mul_inv]
    have := inv_nonneg.2 ht0.le
    calc 2 * (1 - kernelCovariance K (t⁻¹ • z)) * t⁻¹ ≤ 2 * (M * ((t ^ (1 / 4 : ℝ))⁻¹ * ‖z‖ ^ (1 / 4 : ℝ))) * t⁻¹ := by gcongr
      _ = _ := by ring
  have hint : IntegrableOn (fun t : ℝ => 2 * M * ‖z‖ ^ (1 / 4 : ℝ) * t ^ (-(5 / 4) : ℝ)) (Ici 1) :=
    (integrableOn_Ici_iff_integrableOn_Ioi enorm_ne_top).2
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-(5 / 4) : ℝ) < -1) zero_lt_one).const_mul _)
  have hval : ∫ t in Ici (1 : ℝ), 2 * M * ‖z‖ ^ (1 / 4 : ℝ) * t ^ (-(5 / 4) : ℝ) = 8 * M * ‖z‖ ^ (1 / 4 : ℝ) := by
    rw [integral_Ici_eq_integral_Ioi, integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-(5 / 4) : ℝ) < -1) zero_lt_one,
      Real.one_rpow]
    ring
  have h1 : ‖coarseVector K ⟨1, zero_lt_one⟩ z‖ ^ 2 ≤ 8 * M * ‖z‖ ^ (1 / 4 : ℝ) := by
    rw [coarseVector_eq_bandVecM, ← HigherDimLFPP.scaleCov_self, HigherDimLFPP.scaleCov_eq_integral K.2 measurableSet_Ici hS0 hp hp, ← hval]
    exact setIntegral_mono_on (HigherDimLFPP.integrableOn_scalePair K.2 measurableSet_Ici hS0 hp hp) hint measurableSet_Ici hbound
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (by linarith) (by norm_num)) (by positivity))

theorem lintegral_kap_coarse_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Space d,
    ∫⁻ p : ℝ × Space d, (Ici (1 : ℝ)).indicator (fun _ => ‖kap K z p‖ₑ ^ 2) p.1 ≤ ENNReal.ofReal (C * (1 + ‖z‖) ^ (1 / 4 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_coarseVector_le K
  refine ⟨C, hC0, fun z => ?_⟩
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (hC z))
  have h2 : ENNReal.ofReal (‖coarseVector K ⟨1, zero_lt_one⟩ z‖ ^ 2) = ‖coarseVector K ⟨1, zero_lt_one⟩ z‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [h2, Lp.enorm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  refine lintegral_congr_ae ?_
  filter_upwards [coeFn_coarseVector K ⟨1, zero_lt_one⟩ z] with p hp
  rw [hp]
  by_cases h : p.1 ∈ Ici (1 : ℝ)
  · have h0 : p.1 ∈ Ioi (0 : ℝ) := lt_of_lt_of_le zero_lt_one (mem_Ici.1 h)
    rw [indicator_of_mem h, coarseRepresentative, indicator_of_mem h, kap, indicator_of_mem h, indicator_of_mem h0]
  · rw [indicator_of_notMem h, coarseRepresentative, indicator_of_notMem h]
    simp

/-- Cauchy–Schwarz with a weight. -/
theorem lintegral_mul_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ a, f a * g a ∂μ) ^ 2 ≤ (∫⁻ a, f a ∂μ) * ∫⁻ a, f a * g a ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.withDensity f) (p := 2) (q := 2) (by constructor <;> norm_num)
    hg.aemeasurable (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
  simp only [Pi.mul_apply, mul_one, ENNReal.rpow_two] at h
  rw [lintegral_withDensity_eq_lintegral_mul _ hf hg, lintegral_withDensity_eq_lintegral_mul _ hf (hg.pow_const 2),
    lintegral_withDensity_eq_lintegral_mul _ hf measurable_const] at h
  simp only [Pi.mul_apply] at h
  have h2 := pow_le_pow_left' h 2
  rw [mul_pow] at h2
  refine h2.trans (le_of_eq ?_)
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num
  exact mul_comm _ _

theorem enorm_env_le (p : ℝ × Space d) : ‖env K p‖ₑ ≤ ∫⁻ z, ENNReal.ofReal (wt z) * ‖kap K z p‖ₑ := by
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun z => ?_))
  rw [enorm_mul, Real.enorm_of_nonneg (wt_pos z).le, Real.enorm_eq_ofReal_abs, abs_abs, ← Real.enorm_eq_ofReal_abs]

theorem lintegral_env_coarse_lt : ∫⁻ p in {p : ℝ × Space d | 1 ≤ p.1}, ‖env K p‖ₑ ^ 2 < ⊤ := by
  obtain ⟨C, hC0, hC⟩ := lintegral_kap_coarse_le K
  have hB : MeasurableSet {p : ℝ × Space d | 1 ≤ p.1} := measurableSet_le measurable_const measurable_fst
  have hw : Measurable fun z : Space d => ENNReal.ofReal (wt z) := continuous_wt.measurable.ennreal_ofReal
  have hk : Measurable fun q : (ℝ × Space d) × Space d => ‖kap K q.2 q.1‖ₑ :=
    ((measurable_kap K).comp (measurable_snd.prodMk measurable_fst)).enorm
  have hW : ∫⁻ z : Space d, ENNReal.ofReal (wt z) ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal integrable_wt (Eventually.of_forall fun z => (wt_pos z).le)]
    exact ENNReal.ofReal_ne_top
  have h1 : ∀ p : ℝ × Space d, ‖env K p‖ₑ ^ 2 ≤ (∫⁻ z : Space d, ENNReal.ofReal (wt z)) * ∫⁻ z, ENNReal.ofReal (wt z) * ‖kap K z p‖ₑ ^ 2 :=
    fun p => (pow_le_pow_left' (enorm_env_le K p) 2).trans (lintegral_mul_sq_le hw (measurable_kap_left K p).enorm)
  refine (lintegral_mono fun p => h1 p).trans_lt ?_
  rw [lintegral_const_mul' _ _ hW]
  refine ENNReal.mul_lt_top hW.lt_top ?_
  rw [lintegral_lintegral_swap (((hw.comp measurable_snd).mul (hk.pow_const 2)).aemeasurable)]
  have h2 : ∀ z : Space d, ∫⁻ p in {p : ℝ × Space d | 1 ≤ p.1}, ENNReal.ofReal (wt z) * ‖kap K z p‖ₑ ^ 2 ≤
      ENNReal.ofReal (C * (wt z * (1 + ‖z‖) ^ (1 / 4 : ℝ))) := by
    intro z
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, show C * (wt z * (1 + ‖z‖) ^ (1 / 4 : ℝ)) =
      wt z * (C * (1 + ‖z‖) ^ (1 / 4 : ℝ)) by ring, ENNReal.ofReal_mul (wt_pos z).le]
    refine mul_le_mul' le_rfl (le_trans (le_of_eq ?_) (hC z))
    rw [← lintegral_indicator hB]
    exact lintegral_congr fun p => rfl
  refine (lintegral_mono h2).trans_lt ?_
  have h3 := (integrable_wt_mul (d := d) (a := 1 / 4) (by norm_num)).const_mul C
  rw [← ofReal_integral_eq_lintegral_ofReal h3 (Eventually.of_forall fun z => by have := wt_pos z; positivity)]
  exact ENNReal.ofReal_lt_top

theorem exists_env_fine_le [NeZero d] : ∃ C : ℝ, ∀ p : ℝ × Space d, p.1 < 1 → env K p ≤ (Ioo (0 : ℝ) 1).indicator (fun _ => C * wt p.2) p.1 := by
  obtain ⟨ρ, hρ0, hρ⟩ := K.2.exists_radius
  refine ⟨(1 + ρ) ^ ((d : ℝ) + 1 / 2) * ∫ v, K.1 v, fun p hp => ?_⟩
  have hn : p.1 ∉ Ici (1 : ℝ) := fun h => absurd (mem_Ici.1 h) (not_le.2 hp)
  by_cases h0 : p.1 ∈ Ioi (0 : ℝ)
  · have h0' : 0 < p.1 := h0
    rw [indicator_of_mem (show p.1 ∈ Ioo (0 : ℝ) 1 from ⟨h0, hp⟩)]
    have hk : ∀ z, kap K z p = scaleKernel K.1 p.1 (z - p.2) := fun z => by
      rw [kap, indicator_of_mem h0, indicator_of_notMem hn, sub_zero]
    have hs0 : ∀ v, 0 ≤ scaleKernel K.1 p.1 v := fun v => mul_nonneg (Real.rpow_nonneg h0'.le _) (K.2.nonneg _)
    have hKi : Integrable K.1 := K.2.continuous.integrable_of_hasCompactSupport K.2.hasCompactSupport
    have hsi : Integrable fun z => scaleKernel K.1 p.1 (z - p.2) :=
      ((hKi.comp_smul (inv_ne_zero h0'.ne')).const_mul _).comp_sub_right p.2
    have hsv : ∫ z, scaleKernel K.1 p.1 (z - p.2) ≤ ∫ v, K.1 v := by
      rw [integral_sub_right_eq_self (fun z => scaleKernel K.1 p.1 z) p.2]
      simp only [scaleKernel]
      rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume K.1 h0'.le, finrank_euclideanSpace, Fintype.card_fin,
        smul_eq_mul, ← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add h0']
      refine mul_le_of_le_one_left (integral_nonneg K.2.nonneg) (Real.rpow_le_one h0'.le hp.le ?_)
      have : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le
      linarith
    calc env K p ≤ ∫ z, (1 + ρ) ^ ((d : ℝ) + 1 / 2) * wt p.2 * scaleKernel K.1 p.1 (z - p.2) := by
          refine integral_mono (integrable_env K p) (hsi.const_mul _) fun z => ?_
          simp only [hk, abs_of_nonneg (hs0 _)]
          by_cases hz : ‖z - p.2‖ ≤ ρ
          · exact mul_le_mul_of_nonneg_right (wt_le_of_near hz) (hs0 _)
          · have h1 : ρ ≤ ‖p.1⁻¹ • (z - p.2)‖ := by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h0'.le)]
              nlinarith [(one_le_inv₀ h0').2 hp.le, norm_nonneg (z - p.2), not_le.1 hz]
            simp [scaleKernel, hρ _ h1]
      _ ≤ _ := by
          rw [integral_const_mul, mul_right_comm]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsv (by positivity)) (wt_pos _).le |>.trans_eq' (by ring)
  · have hk : ∀ z, kap K z p = 0 := fun z => by rw [kap, indicator_of_notMem h0, indicator_of_notMem hn, sub_zero]
    rw [indicator_of_notMem fun h => h0 h.1]
    simp [env, hk]

/-- **The envelope is square integrable.** -/
theorem memLp_env [NeZero d] : MemLp (env K) 2 volume := by
  obtain ⟨C, hC⟩ := exists_env_fine_le K
  have hB : MeasurableSet {p : ℝ × Space d | 1 ≤ p.1} := measurableSet_le measurable_const measurable_fst
  refine ⟨(measurable_env K).aestronglyMeasurable, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [← lintegral_add_compl _ hB]
  refine ENNReal.add_lt_top.2 ⟨lintegral_env_coarse_lt K, ?_⟩
  have hsq : Integrable fun y : Space d => (C * wt y) ^ 2 := by
    refine (integrable_wt.const_mul (C ^ 2)).mono' ((continuous_const.mul continuous_wt).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith [wt_pos y, wt_le_one y]) (sq_nonneg _)
  have h1 : ∀ p ∈ {p : ℝ × Space d | 1 ≤ p.1}ᶜ, ‖env K p‖ₑ ^ 2 ≤
      (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ≥0∞)) p.1 * ENNReal.ofReal ((C * wt p.2) ^ 2) := by
    intro p hp
    have hp1 : p.1 < 1 := not_le.1 hp
    have h2 := hC p hp1
    rw [Real.enorm_of_nonneg (env_nonneg K p), ← ENNReal.ofReal_pow (env_nonneg K p)]
    by_cases h : p.1 ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem h] at h2 ⊢
      rw [one_mul]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (env_nonneg K p) h2 2)
    · rw [indicator_of_notMem h] at h2 ⊢
      rw [le_antisymm h2 (env_nonneg K p)]; simp
  refine (setLIntegral_mono' hB.compl h1).trans_lt ((setLIntegral_le_lintegral _ _).trans_lt ?_)
  rw [Measure.volume_eq_prod, lintegral_prod_mul (f := (Ioo (0 : ℝ) 1).indicator fun _ => (1 : ℝ≥0∞))
    (g := fun y : Space d => ENNReal.ofReal ((C * wt y) ^ 2)) (measurable_const.indicator measurableSet_Ioo).aemeasurable
    ((continuous_const.mul continuous_wt).pow 2).measurable.ennreal_ofReal.aemeasurable]
  refine ENNReal.mul_lt_top ?_ ?_
  · rw [lintegral_indicator measurableSet_Ioo]; simp
  · rw [← ofReal_integral_eq_lintegral_ofReal hsq (Eventually.of_forall fun y => sq_nonneg _)]
    exact ENNReal.ofReal_lt_top

theorem Adm.memLp [NeZero d] {φ : Space d → ℝ} {A : ℝ} (h : Adm φ A) : MemLp (tfun K φ) 2 volume := by
  refine ((memLp_env K).const_mul A).mono (measurable_tfun K h.cont.measurable).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  exact (abs_tfun_le K h p).trans (le_abs_self _)

end NonposCharge.Proofs.S13Res
