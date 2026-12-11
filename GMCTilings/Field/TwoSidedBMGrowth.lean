import GMCTilings.Field.TwoSidedBM
import ParameterizedWalk.Brownian.ContinuousMartingale
import Mathlib

/-!
# Increments of two-sided Brownian motion, Doob's inequality, and sublinear growth

The increments `t ↦ B(a + σt) - B(a)`, `σ = ±1`, are one-sided Brownian motions, so they are continuous `L²` martingales, and PW's Doob
inequality gives `E sup_{s ≤ T} (B(a + σs) - B(a))² ≤ 4T`. Summing over dyadic `T` gives `B_t/t → 0` almost surely in both directions.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace GMCTilings

variable {Ω : Type*} [MeasurableSpace Ω] {B : Ω → C(ℝ, ℝ)} {P : Measure Ω}

/-- The covariance of two increments. -/
lemma IsBMPath.covariance_incr (hB : IsBMPath B P) (a b c e : ℝ) :
    cov[fun ω => B ω a - B ω b, fun ω => B ω c - B ω e; P] =
      (|a - e| + |b - c| - |a - c| - |b - e|) / 2 := by
  have := hB.isProbabilityMeasure
  have hL := hB.memLp_eval
  have hce : MemLp (fun ω => B ω c - B ω e) 2 P := (hL c).sub (hL e)
  rw [covariance_fun_sub_left (hL a) (hL b) hce,
    covariance_fun_sub_right (hL a) (hL c) (hL e), covariance_fun_sub_right (hL b) (hL c) (hL e),
    hB.covariance_eq, hB.covariance_eq, hB.covariance_eq, hB.covariance_eq]
  ring

/-- The variance of an increment. -/
lemma IsBMPath.variance_incr (hB : IsBMPath B P) (a b : ℝ) :
    Var[fun ω => B ω a - B ω b; P] = |a - b| := by
  have hm : AEMeasurable (fun ω => B ω a - B ω b) P :=
    ((hB.measurable_eval a).sub (hB.measurable_eval b)).aemeasurable
  rw [← covariance_self hm, hB.covariance_incr, abs_sub_comm b a]
  simp

/-- The increment process from `a` in the direction `σ`. -/
def incrProc (B : Ω → C(ℝ, ℝ)) (a σ : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := B ω (a + σ * t) - B ω a

lemma measurable_incrProc (hB : IsBMPath B P) (a σ : ℝ) (t : ℝ≥0) : Measurable (incrProc B a σ t) :=
  (hB.measurable_eval _).sub (hB.measurable_eval _)

omit [MeasurableSpace Ω] in
lemma continuous_incrProc (a σ : ℝ) (ω : Ω) : Continuous fun t : ℝ≥0 => incrProc B a σ t ω := by
  unfold incrProc
  exact ((B ω).continuous.comp (by fun_prop)).sub continuous_const

/-- The increments form a one-sided pre-Brownian motion, for `|σ| = 1`. -/
theorem isPreBrownianReal_incrProc (hB : IsBMPath B P) (a : ℝ) {σ : ℝ} (hσ : |σ| = 1) :
    IsPreBrownianReal (incrProc B a σ) P := by
  have := hB.isProbabilityMeasure
  have hL := hB.memLp_eval
  refine IsGaussianProcess.isPreBrownianReal_of_covariance ?_ (fun t => ?_) (fun s t hst => ?_)
  · refine hB.gaussian.of_isGaussianProcess fun t => ?_
    let J : Finset ℝ := {a + σ * t, a}
    exact ⟨J, { toFun := fun x => x ⟨a + σ * t, by simp [J]⟩ - x ⟨a, by simp [J]⟩
                map_add' := fun x y => by simp only [Pi.add_apply]; ring
                map_smul' := fun c x => by
                  simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
                cont := by fun_prop }, fun ω => rfl⟩
  · unfold incrProc
    change ∫ ω, (B ω (a + σ * t) - B ω a) ∂P = 0
    rw [integral_sub ((hL _).integrable one_le_two) ((hL _).integrable one_le_two), hB.centered, hB.centered,
      sub_zero]
  · change cov[fun ω => B ω (a + σ * s) - B ω a, fun ω => B ω (a + σ * t) - B ω a; P] = s
    rw [hB.covariance_incr]
    have hst' : (s : ℝ) ≤ t := hst
    have h1 : a + σ * s - a = σ * s := by ring
    have h2 : a - (a + σ * t) = -(σ * t) := by ring
    have h3 : a + σ * s - (a + σ * t) = σ * (s - t) := by ring
    rw [h1, h2, h3, sub_self, abs_zero, abs_neg, abs_mul, abs_mul, abs_mul, hσ,
      NNReal.abs_eq, NNReal.abs_eq, abs_of_nonpos (by linarith : (s : ℝ) - t ≤ 0)]
    ring

/-- A continuous pre-Brownian motion is a martingale for its natural filtration. -/
theorem martingale_of_isPreBrownianReal {M : ℝ≥0 → Ω → ℝ} (hM : IsPreBrownianReal M P)
    (hm : ∀ t, Measurable (M t)) :
    Martingale M (Filtration.natural M fun t => (hm t).stronglyMeasurable) P := by
  have := hM.isGaussianProcess.isProbabilityMeasure
  have hint : ∀ t, Integrable (M t) P := hM.integrable_eval
  set 𝓕 := Filtration.natural M fun t => (hm t).stronglyMeasurable
  refine ⟨Filtration.stronglyAdapted_natural _, fun s t hst => ?_⟩
  obtain ⟨r, rfl⟩ : ∃ r, t = s + r := ⟨t - s, (add_tsub_cancel_of_le hst).symm⟩
  -- the increment is independent of the past
  have hind := hM.indepFun_shift s
  have hle : (𝓕 s) ≤ MeasurableSpace.comap (fun ω (u : Iic s) => M u ω) MeasurableSpace.pi := by
    refine iSup₂_le fun u hu => ?_
    have hc : (M u) = (fun x : Iic s → ℝ => x ⟨u, hu⟩) ∘ (fun ω (u : Iic s) => M u ω) := rfl
    rw [hc, ← MeasurableSpace.comap_comp]
    refine MeasurableSpace.comap_mono ?_
    rw [BorelSpace.measurable_eq (α := ℝ)]
    exact (measurable_pi_apply (⟨u, hu⟩ : Iic s)).comap_le
  have hind2 : Indep (MeasurableSpace.comap (fun ω => M (s + r) ω - M s ω) inferInstance)
      (𝓕 s) P := by
    have h1 : IndepFun (fun ω => M (s + r) ω - M s ω) (fun ω (u : Iic s) => M u ω) P :=
      hind.comp (φ := fun x : ℝ≥0 → ℝ => x r) (ψ := id) (measurable_pi_apply r) measurable_id
    exact indep_of_indep_of_le_right h1 hle
  have hmeas : Measurable (fun ω => M (s + r) ω - M s ω) := (hm _).sub (hm _)
  have hce : P[(fun ω => M (s + r) ω - M s ω)|𝓕 s] =ᵐ[P] fun _ => ∫ ω, (M (s + r) ω - M s ω) ∂P :=
    condExp_indep_eq hmeas.comap_le (𝓕.le s)
      (comap_measurable _).stronglyMeasurable hind2
  have h0 : ∫ ω, (M (s + r) ω - M s ω) ∂P = 0 := by
    rw [integral_sub (hint _) (hint _), hM.integral_eval, hM.integral_eval, sub_zero]
  have hsplit : M (s + r) = (fun ω => M (s + r) ω - M s ω) + M s := by
    funext ω; simp
  have hs : P[M s|𝓕 s] =ᵐ[P] M s :=
    (condExp_of_stronglyMeasurable (𝓕.le s) (Filtration.stronglyAdapted_natural _ s) (hint s)).eventuallyEq
  have hadd := condExp_add ((hint (s + r)).sub (hint s)) (hint s) (𝓕 s)
  have hfun : (fun ω => M (s + r) ω - M s ω) = M (s + r) - M s := rfl
  rw [hfun] at hce h0 hsplit
  rw [hsplit]
  filter_upwards [hadd, hce, hs] with ω h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]
  have h4 : ∫ ω, (M (s + r) - M s) ω ∂P = 0 := h0
  rw [h4, zero_add]

/-- **Doob**: `E sup_{s ≤ T} M_s² ≤ 4T` for a continuous pre-Brownian `M`. -/
theorem lintegral_iSupSq_le_of_preBrownian {M : ℝ≥0 → Ω → ℝ} (hM : IsPreBrownianReal M P)
    (hm : ∀ t, Measurable (M t)) (hc : ∀ ω, Continuous fun t => M t ω) (T : ℝ≥0) :
    ∫⁻ ω, ParameterizedWalk.iSupSq M T ω ∂P ≤ 4 * (T : ℝ≥0∞) := by
  have := hM.isGaussianProcess.isProbabilityMeasure
  have hmart := martingale_of_isPreBrownianReal hM hm
  have hL : ∀ t, MemLp (M t) 2 P := fun t => (hM.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  refine (ParameterizedWalk.lintegral_iSupSq_le hmart hc hL T).trans ?_
  gcongr
  have h2 : ∫⁻ ω, ENNReal.ofReal (M T ω ^ 2) ∂P = ENNReal.ofReal (∫ ω, M T ω ^ 2 ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal ((hL T).integrable_sq) (ae_of_all _ fun _ => sq_nonneg _)).symm
  have hlaw := hM.hasLaw_eval T
  have hv : ∫ ω, M T ω ^ 2 ∂P = T := by
    have h3 := hM.covariance_eval T T
    rw [covariance_self (hm T).aemeasurable, variance_eq_sub (hL T), hM.integral_eval, min_self] at h3
    simp only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, sub_zero] at h3
    exact h3
  rw [h2, hv]
  simp

/-! ### Sublinear growth -/

/-- `ω(t)/t → 0` as `t → ±∞`. -/
def Sublinear (ω : ℝ → ℝ) : Prop :=
  Tendsto (fun t => ω t / t) atTop (𝓝 0) ∧ Tendsto (fun t => ω t / t) atBot (𝓝 0)

/-- At most polynomial growth. -/
def PolyGrowth (ω : ℝ → ℝ) : Prop := ∃ (C : ℝ) (N : ℕ), ∀ t, |ω t| ≤ C * (1 + |t|) ^ N

/-- A continuous sublinear path has at most linear growth. -/
lemma Sublinear.exists_linear {ω : ℝ → ℝ} (h : Sublinear ω) (hc : Continuous ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |ω t| ≤ C * (1 + |t|) := by
  have h1 : ∀ᶠ t in atTop, |ω t / t| < 1 := by
    have := h.1.abs
    rw [abs_zero] at this
    exact this.eventually (gt_mem_nhds one_pos)
  have h2 : ∀ᶠ t in atBot, |ω t / t| < 1 := by
    have := h.2.abs
    rw [abs_zero] at this
    exact this.eventually (gt_mem_nhds one_pos)
  obtain ⟨L₁, hL₁⟩ := (h1.and (eventually_gt_atTop 0)).exists_forall_of_atTop
  obtain ⟨L₂, hL₂⟩ := (h2.and (eventually_lt_atBot 0)).exists_forall_of_atBot
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc L₂ L₁) hc.continuousOn
  have hnn : 0 ≤ |C₀| := abs_nonneg _
  refine ⟨|C₀| + 1, by linarith, fun t => ?_⟩
  by_cases hin : t ∈ Icc L₂ L₁
  · have := hC₀ t hin
    rw [Real.norm_eq_abs] at this
    have h3 := le_abs_self C₀
    nlinarith [abs_nonneg t]
  · rw [mem_Icc, not_and_or, not_le, not_le] at hin
    rcases hin with hlt | hgt
    · obtain ⟨h4, h5⟩ := hL₂ t hlt.le
      rw [abs_div, div_lt_one (abs_pos.2 h5.ne)] at h4
      nlinarith [abs_nonneg t]
    · obtain ⟨h4, h5⟩ := hL₁ t hgt.le
      rw [abs_div, div_lt_one (abs_pos.2 h5.ne')] at h4
      nlinarith [abs_nonneg t]

lemma Sublinear.polyGrowth {ω : ℝ → ℝ} (h : Sublinear ω) (hc : Continuous ω) : PolyGrowth ω := by
  obtain ⟨C, -, hC⟩ := h.exists_linear hc
  exact ⟨C, 1, fun t => by rw [pow_one]; exact hC t⟩

/-- The deterministic step: a dyadic bound on the suprema gives `f(t)/t → 0`. -/
lemma tendsto_div_of_dyadic {f : ℝ≥0 → ℝ} {S : ℕ → ℝ≥0∞}
    (hS : ∀ k (t : ℝ≥0), t ≤ 2 ^ (k + 1) → ENNReal.ofReal (f t ^ 2) ≤ S k)
    (hlim : Tendsto (fun k => S k / 4 ^ k) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ => f t.toNNReal / t) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ENNReal.ofReal ((ε / 2) ^ 2) := ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨K, hK⟩ := ((ENNReal.tendsto_nhds_zero.1 hlim) _ hε2).exists_forall_of_atTop
  refine ⟨2 ^ K, fun t ht => ?_⟩
  have ht1 : (1 : ℝ) ≤ t := le_trans (one_le_pow₀ (by norm_num)) ht
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near ht1 (by norm_num : (1 : ℝ) < 2)
  have hkK : K ≤ k := by
    by_contra hlt
    push Not at hlt
    have : (2 : ℝ) ^ (k + 1) ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hlt
    linarith
  have ht0 : 0 < t := by linarith
  have hb := hS k t.toNNReal (by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht0.le]
    push_cast
    exact hk2.le)
  have hle : S k / 4 ^ k ≤ ENNReal.ofReal ((ε / 2) ^ 2) := hK k hkK
  have h4 : (4 : ℝ≥0∞) ^ k ≠ 0 := by positivity
  have h4' : (4 : ℝ≥0∞) ^ k ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have hb2 : ENNReal.ofReal (f t.toNNReal ^ 2) ≤ ENNReal.ofReal ((ε / 2) ^ 2) * 4 ^ k :=
    hb.trans ((ENNReal.div_le_iff h4 h4').1 hle)
  have h4r : ((4 : ℝ≥0∞) ^ k) = ENNReal.ofReal ((2 : ℝ) ^ k * 2 ^ k) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
    rw [← mul_pow]
    norm_num
  rw [h4r, ← ENNReal.ofReal_mul (by positivity)] at hb2
  have hb3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hb2
  have hb4 : f t.toNNReal ^ 2 ≤ (ε / 2 * t) ^ 2 := by
    refine hb3.trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : (2 : ℝ) ^ k * 2 ^ k ≤ t * t := mul_le_mul hk1 hk1 (by positivity) ht0.le
    nlinarith
  have hpos : 0 < ε / 2 * t := by positivity
  have habs : |f t.toNNReal| ≤ ε / 2 * t := abs_le_of_sq_le_sq hb4 hpos.le
  rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos ht0, div_lt_iff₀ ht0]
  have : ε / 2 * t < ε * t := by nlinarith
  linarith

/-- **Sublinear growth of two-sided Brownian motion**, almost surely. -/
theorem IsBMPath.ae_sublinear (hB : IsBMPath B P) : ∀ᵐ ω ∂P, Sublinear (B ω) := by
  have := hB.isProbabilityMeasure
  -- the summable dyadic bound in the direction `σ`
  have key : ∀ σ : ℝ, |σ| = 1 → ∀ᵐ ω ∂P,
      Tendsto (fun k => ParameterizedWalk.iSupSq (incrProc B 0 σ) (2 ^ (k + 1)) ω / 4 ^ k) atTop (𝓝 0) := by
    intro σ hσ
    have hpre := isPreBrownianReal_incrProc hB 0 hσ
    have hmeas : ∀ t, Measurable (incrProc B 0 σ t) := measurable_incrProc hB 0 σ
    have hmart := martingale_of_isPreBrownianReal hpre hmeas
    have hmS : ∀ T, Measurable (ParameterizedWalk.iSupSq (incrProc B 0 σ) T) := fun T =>
      (ParameterizedWalk.measurable_iSupSq hmart.1 (continuous_incrProc 0 σ) T).mono
        le_rfl le_rfl
    have hbd : ∀ k : ℕ, ∫⁻ ω, ParameterizedWalk.iSupSq (incrProc B 0 σ) (2 ^ (k + 1)) ω / 4 ^ k ∂P ≤
        8 * (2⁻¹ : ℝ≥0∞) ^ k := fun k => by
      simp_rw [div_eq_mul_inv]
      rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (by positivity))]
      have h1 := lintegral_iSupSq_le_of_preBrownian hpre hmeas (continuous_incrProc 0 σ) (2 ^ (k + 1))
      calc _ ≤ 4 * ((2 ^ (k + 1) : ℝ≥0) : ℝ≥0∞) * ((4 : ℝ≥0∞) ^ k)⁻¹ := by gcongr
        _ = 8 * (2⁻¹ : ℝ≥0∞) ^ k := by
            push_cast
            have e4 : (4 : ℝ≥0∞) ^ k = 2 ^ k * 2 ^ k := by
              rw [← mul_pow]; norm_num
            have h2 : (2 : ℝ≥0∞) ^ k ≠ 0 := by positivity
            have h2' : (2 : ℝ≥0∞) ^ k ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
            rw [e4, ENNReal.mul_inv (Or.inl h2) (Or.inl h2'), pow_succ, ENNReal.inv_pow]
            calc 4 * (2 ^ k * 2) * (((2 : ℝ≥0∞)⁻¹) ^ k * ((2 : ℝ≥0∞)⁻¹) ^ k) =
                8 * (2 ^ k * ((2 : ℝ≥0∞)⁻¹) ^ k) * ((2 : ℝ≥0∞)⁻¹) ^ k := by
                  have : (4 : ℝ≥0∞) * 2 = 8 := by norm_num
                  rw [← this]; ring
              _ = 8 * (2⁻¹ : ℝ≥0∞) ^ k := by
                  rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, mul_one]
    have hsum : ∫⁻ ω, ∑' k : ℕ, ParameterizedWalk.iSupSq (incrProc B 0 σ) (2 ^ (k + 1)) ω / 4 ^ k ∂P ≠ ⊤ := by
      rw [lintegral_tsum fun k => ((hmS _).div_const _).aemeasurable]
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbd)
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      have : (1 : ℝ≥0∞) - 2⁻¹ ≠ 0 := by
        rw [ne_eq, tsub_eq_zero_iff_le, not_le]
        exact ENNReal.inv_lt_one.2 (by norm_num)
      exact ENNReal.mul_ne_top (by norm_num) (ENNReal.inv_ne_top.2 this)
    filter_upwards [ae_lt_top (Measurable.tsum fun k => (hmS _).div_const _) hsum] with ω hω
    exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  filter_upwards [key 1 (by simp), key (-1) (by simp), hB.zero] with ω h1 h2 h0
  have hin : ∀ σ : ℝ, ∀ (k : ℕ) (t : ℝ≥0), t ≤ 2 ^ (k + 1) →
      ENNReal.ofReal (incrProc B 0 σ t ω ^ 2) ≤ ParameterizedWalk.iSupSq (incrProc B 0 σ) (2 ^ (k + 1)) ω :=
    fun σ k t ht => ParameterizedWalk.ofReal_sq_le_iSupSq _ ht ω
  have hp := tendsto_div_of_dyadic (hin 1 ) h1
  have hn := tendsto_div_of_dyadic (hin (-1)) h2
  refine ⟨?_, ?_⟩
  · refine hp.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp [incrProc, h0, Real.coe_toNNReal _ ht]
  · have htt : Tendsto (fun t : ℝ => -t) atBot atTop := tendsto_neg_atBot_atTop
    have := (hn.comp htt).neg
    rw [neg_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_le_atBot 0] with t ht
    have ht' : 0 ≤ -t := by linarith
    simp only [Function.comp, incrProc, h0, zero_add, sub_zero, Real.coe_toNNReal _ ht']
    rw [show (-1 : ℝ) * -t = t by ring, div_neg, neg_neg]

end GMCTilings
