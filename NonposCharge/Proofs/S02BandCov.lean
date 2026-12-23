import NonposCharge.Defs.S02

/-!
# Lemmas 2.16 and 2.17 (`lem:cov`, `lem:covlog`): the covariance of the band fields
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- `∫_a^b Γ(v/u) du/u`. -/
def covInt (K : NoiseKernel d) (v : Space d) (a b : ℝ) : ℝ := ∫ u in a..b, kernelCovariance K (u⁻¹ • v) / u

theorem covInt_integrable (K : NoiseKernel d) (v : Space d) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun u => kernelCovariance K (u⁻¹ • v) / u) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hab]
  exact HigherDimLFPP.continuousOn_autoCorr_div K.2 ha b v

theorem covInt_nonneg (K : NoiseKernel d) (v : Space d) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : 0 ≤ covInt K v a b :=
  intervalIntegral.integral_nonneg hab fun _ hu =>
    div_nonneg (HigherDimLFPP.autoCorr_nonneg K.2 _) (ha.le.trans hu.1)

theorem covInt_add (K : NoiseKernel d) (v : Space d) {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    covInt K v a b + covInt K v b c = covInt K v a c :=
  intervalIntegral.integral_add_adjacent_intervals (covInt_integrable K v ha hab)
    (covInt_integrable K v (ha.trans_le hab) hbc)

theorem intervalIntegrable_one_div {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun u : ℝ => 1 / u) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hab]
  exact continuousOn_const.div continuousOn_id fun u hu => (ha.trans_le hu.1).ne'

theorem covInt_le (K : NoiseKernel d) (v : Space d) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    covInt K v a b ≤ Real.log (b / a) := by
  rw [← integral_one_div_of_pos ha (ha.trans_le hab)]
  exact intervalIntegral.integral_mono_on hab (covInt_integrable K v ha hab) (intervalIntegrable_one_div ha hab)
    fun u hu => div_le_div_of_nonneg_right (HigherDimLFPP.autoCorr_le_one K.2 _) (ha.le.trans hu.1)

theorem covInt_eq_inner (K : NoiseKernel d) (x y : Space d) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    covInt K (x - y) a b = inner ℝ (HigherDimLFPP.bandVec K.1 a b x) (HigherDimLFPP.bandVec K.1 a b y) := by
  rw [HigherDimLFPP.inner_bandVec K.2 ha ha, max_self, min_self, covInt, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo]

/-- `∫_a^b (1 - Γ(v/u)) du/u ≤ L |v|²/(2a²)` when `1 - Γ(w) ≤ L |w|²`. -/
theorem log_sub_covInt_le (K : NoiseKernel d) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ w, 1 - kernelCovariance K w ≤ L * ‖w‖ ^ 2) (x y : Space d) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Real.log (b / a) - covInt K (x - y) a b ≤ L * ‖x - y‖ ^ 2 / a ^ 2 / 2 := by
  have h := HigherDimLFPP.norm_bandVec_sub_sq_le K.2 hL0 hL ha b x y
  rw [norm_sub_sq_real, HigherDimLFPP.norm_bandVec_sq K.2 ha hab, HigherDimLFPP.norm_bandVec_sq K.2 ha hab,
    ← covInt_eq_inner K x y ha hab] at h
  linarith

/-- `Γ(v) = 0` for `|v| ≥ 2 R_K`; the radius `|w| = R_K` itself is included by continuity of `K`. -/
theorem kernelCovariance_eq_zero {K : NoiseKernel d} {R : ℝ} (hR : IsKernelRadius K R) {v : Space d} (hv : 2 * R ≤ ‖v‖) :
    kernelCovariance K v = 0 := by
  refine HigherDimLFPP.autoCorr_eq_zero_of_two_mul_le (fun y hy => ?_) hv
  have hy0 : 0 < ‖y‖ := by linarith [hR.1]
  have hc : Tendsto (fun e : ℝ => K.1 (e • y)) (𝓝[>] 1) (𝓝 (K.1 y)) := by
    have h : Continuous fun e : ℝ => K.1 (e • y) := K.2.continuous.comp (continuous_id.smul continuous_const)
    have h1 := h.tendsto 1
    rw [one_smul] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique (hc.congr' ?_) tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with e he
  have he1 : (1 : ℝ) < e := he
  refine hR.2 _ ?_
  rw [norm_smul, Real.norm_of_nonneg (by linarith)]
  nlinarith

/-- Every kernel has an admissible radius. -/
theorem exists_isKernelRadius (K : NoiseKernel d) : ∃ R, IsKernelRadius K R := by
  obtain ⟨ρ, -, hρ⟩ := K.2.exists_radius
  exact ⟨max ρ 1, le_max_right _ _, fun v hv => hρ v ((le_max_left _ _).trans hv.le)⟩

/-- Scales below `|v|/(2 R_K)` do not contribute: `∫_a^{|v|} Γ(v/u) du/u ≤ log(2 R_K)`. -/
theorem covInt_below_le {K : NoiseKernel d} {R : ℝ} (hR : IsKernelRadius K R) {v : Space d} {a : ℝ} (ha : 0 < a)
    (hav : a ≤ ‖v‖) : covInt K v a ‖v‖ ≤ Real.log (2 * R) := by
  have hv : 0 < ‖v‖ := ha.trans_le hav
  have hR0 : 0 < 2 * R := by linarith [hR.1]
  rcases le_total (‖v‖ / (2 * R)) a with h | h
  · refine (covInt_le K v ha hav).trans (Real.log_le_log (by positivity) ?_)
    rw [div_le_iff₀ hR0] at h
    rw [div_le_iff₀ ha]; linarith
  · have hc : 0 < ‖v‖ / (2 * R) := by positivity
    have hcv : ‖v‖ / (2 * R) ≤ ‖v‖ := div_le_self hv.le (by linarith [hR.1])
    have h0 : covInt K v a (‖v‖ / (2 * R)) = 0 := by
      rw [covInt, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_, intervalIntegral.integral_zero]
      rw [uIcc_of_le h] at hu
      have hu0 : 0 < u := ha.trans_le hu.1
      have h1 : 2 * R ≤ ‖u⁻¹ • v‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hu0.le), inv_mul_eq_div, le_div_iff₀ hu0]
        have := (le_div_iff₀ hR0).1 hu.2
        linarith
      simp only [kernelCovariance_eq_zero hR h1, zero_div]
    rw [← covInt_add K v ha h hcv, h0, zero_add]
    refine (covInt_le K v hc hcv).trans_eq ?_
    congr 1; field_simp

theorem scale_pos (s : ℝ) : (0 : ℝ) < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) _

theorem scale_le {s t : ℝ} (h : s ≤ t) : (2 : ℝ) ^ (-t) ≤ (2 : ℝ) ^ (-s) :=
  Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg h)

theorem log_scale_div (s t : ℝ) : Real.log ((2 : ℝ) ^ (-s) / (2 : ℝ) ^ (-t)) = (t - s) * Real.log 2 := by
  rw [Real.log_div (scale_pos _).ne' (scale_pos _).ne', Real.log_rpow two_pos, Real.log_rpow two_pos]; ring

section
variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem bandCov_eq_covInt (S : Setup K P) {s t : ℝ} (hst : s ≤ t) (x y : Space d) :
    S.bandCov s t x y = covInt K (x - y) ((2 : ℝ) ^ (-t)) ((2 : ℝ) ^ (-s)) := by
  rw [S.bandCov_eq_inner hst, covInt_eq_inner K x y (scale_pos _) (scale_le hst)]

theorem bandCov_self (S : Setup K P) {s t : ℝ} (hst : s ≤ t) (x : Space d) :
    S.bandCov s t x x = (t - s) * Real.log 2 := by
  rw [S.bandCov_eq_inner hst, real_inner_self_eq_norm_sq, HigherDimLFPP.norm_bandVec_sq K.2 (scale_pos _) (scale_le hst),
    log_scale_div]

end

variable [NeZero d]

/-- **Lemma 2.16** (`lem:cov`). -/
theorem band_covariance (hd : 3 ≤ d) (K : NoiseKernel d) :
    ((∀ v, 0 ≤ kernelCovariance K v ∧ kernelCovariance K v ≤ kernelCovariance K 0) ∧ kernelCovariance K 0 = 1 ∧
      (∃ C : ℝ, 0 < C ∧ ∀ v, 1 - kernelCovariance K v ≤ C * ‖v‖ ^ 2) ∧
      ∀ R, IsKernelRadius K R → ∀ v, 2 * R ≤ ‖v‖ → kernelCovariance K v = 0) ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {s t : ℝ}, s < t → ∀ x y : Space d,
      S.bandCov s t x y = (∫ u in ((2 : ℝ) ^ (-t))..((2 : ℝ) ^ (-s)), kernelCovariance K (u⁻¹ • (x - y)) / u) ∧
      0 ≤ S.bandCov s t x y ∧
      (∀ x' y' : Space d, x' - y' = x - y → S.bandCov s t x' y' = S.bandCov s t x y) ∧
      Var[S.H s t x; P] = (t - s) * Real.log 2 ∧
      ∀ {r : ℝ}, t < r → S.bandCov s r x y = S.bandCov s t x y + S.bandCov t r x y ∧
        S.bandCov s t x y ≤ S.bandCov s r x y := by
  refine ⟨⟨fun v => ⟨HigherDimLFPP.autoCorr_nonneg K.2 v, ?_⟩, kernelCovariance_zero K, ?_,
    fun R hR v hv => kernelCovariance_eq_zero hR hv⟩, ?_⟩
  · rw [kernelCovariance_zero]; exact HigherDimLFPP.autoCorr_le_one K.2 v
  · obtain ⟨C, hC0, hC⟩ := kernelCovariance_quadraticBound K
    exact ⟨C + 1, by linarith, fun v => (hC v).2.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))⟩
  · intro Ω _ P S s t hst x y
    refine ⟨bandCov_eq_covInt S hst.le x y, ?_, fun x' y' h => ?_, ?_, fun {r} htr => ?_⟩
    · rw [bandCov_eq_covInt S hst.le]; exact covInt_nonneg K _ (scale_pos _) (scale_le hst.le)
    · rw [bandCov_eq_covInt S hst.le, bandCov_eq_covInt S hst.le, h]
    · rw [← bandCov_self S hst.le x, Setup.bandCov, covariance_self (S.measurable_H hst.le x).aemeasurable]
    · have h := covInt_add K (x - y) (scale_pos (-r)) (scale_le htr.le) (scale_le hst.le)
      have h0 := covInt_nonneg K (x - y) (scale_pos (-r)) (scale_le htr.le)
      rw [bandCov_eq_covInt S hst.le, bandCov_eq_covInt S htr.le, bandCov_eq_covInt S (hst.trans htr).le]
      constructor <;> linarith

/-- **Lemma 2.17** (`lem:covlog`). -/
theorem band_covariance_log (hd : 3 ≤ d) (K : NoiseKernel d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {s t : ℝ}, s < t →
      ∀ x y : Space d, ‖x - y‖ ≤ (2 : ℝ) ^ (-s) →
        |S.bandCov s t x y -
          (if x = y then t - s else min (t - s) (Real.logb 2 ((2 : ℝ) ^ (-s) / ‖x - y‖))) * Real.log 2| ≤ C := by
  obtain ⟨L, hL0, hL⟩ := kernelCovariance_quadraticBound K
  obtain ⟨R, hR⟩ := exists_isKernelRadius K
  have hlogR : 0 < Real.log (2 * R) := Real.log_pos (by linarith [hR.1])
  refine ⟨L / 2 + Real.log (2 * R), by positivity, fun {Ω _ P} S {s t} hst x y hxy => ?_⟩
  by_cases h : x = y
  · subst h
    rw [ite_eq_left rfl, bandCov_self S hst.le, sub_self, abs_zero]; positivity
  have hv : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ha := scale_pos (-t)
  have hb := scale_pos (-s)
  rw [ite_eq_right h, min_mul_of_nonneg _ _ hl2.le, Real.logb, div_mul_cancel₀ _ hl2.ne', ← log_scale_div s t,
    bandCov_eq_covInt S hst.le]
  -- the contribution of the scales in `(ρ, 2^{-s})`, `ρ ≥ |x - y|`
  have key : ∀ ρ, ‖x - y‖ ≤ ρ → ρ ≤ (2 : ℝ) ^ (-s) →
      Real.log ((2 : ℝ) ^ (-s) / ρ) - covInt K (x - y) ρ ((2 : ℝ) ^ (-s)) ≤ L / 2 := by
    intro ρ h1 h2
    have hρ : 0 < ρ := hv.trans_le h1
    refine (log_sub_covInt_le K hL0 (fun w => (hL w).2) x y hρ h2).trans ?_
    refine div_le_div_of_nonneg_right ?_ two_pos.le
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le h1 2) hL0
  rcases le_total ‖x - y‖ ((2 : ℝ) ^ (-t)) with hc | hc
  · have hmin : Real.log ((2 : ℝ) ^ (-s) / (2 : ℝ) ^ (-t)) ≤ Real.log ((2 : ℝ) ^ (-s) / ‖x - y‖) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_left hb.le hv hc)
    rw [min_eq_left hmin, abs_le]
    have h1 := key _ hc (scale_le hst.le)
    have h2 := covInt_le K (x - y) ha (scale_le hst.le)
    constructor <;> linarith
  · have hmin : Real.log ((2 : ℝ) ^ (-s) / ‖x - y‖) ≤ Real.log ((2 : ℝ) ^ (-s) / (2 : ℝ) ^ (-t)) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_left hb.le ha hc)
    rw [min_eq_right hmin, abs_le, ← covInt_add K (x - y) ha hc hxy]
    have h1 := key _ le_rfl hxy
    have h2 := covInt_le K (x - y) hv hxy
    have h3 := covInt_below_le hR ha hc
    have h4 := covInt_nonneg K (x - y) ha hc
    constructor <;> linarith

end NonposCharge.Proofs
