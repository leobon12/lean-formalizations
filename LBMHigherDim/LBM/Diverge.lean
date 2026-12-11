import LBMHigherDim.LBM.Increase
import LBMHigherDim.LBM.Transience
import LBMHigherDim.GMC.Moments.FieldFacts
import LBMHigherDim.Field.Variance

/-!
# Theorem 5.12 (B4): divergence of the clock from every start (`ClockDivergeInput`)

Route (fixed times instead of the blueprint's exit times): with `L_k = (k+1)²`, `c_k = e^{L_k}`, Lemma L2.14 at the fixed time 1
gives `F_h[B](c_k²) = a_k Y_k`, `a_k = c_k^{αQ} e^{α h_{c_k}(0)}`, `Y_k = F_{h^{ϕ_k}}[B^{(k)}](1)`, where `(h^{ϕ_k}, B^{(k)})` has the
law of `(h, B)` and `Y = F_h[B](1) > 0` a.s. by (B3). `a_k ≥ e^{αQ L_k/2} → ∞` eventually a.s. by Chebyshev and Borel–Cantelli:
`h_c(0) = h_c(0) − h_1(0)` is a centred Gaussian with variance `φ_d(log c) = Var(h_{1/c}(0)) ≤ log c + C₀` (FIELD's Lemma 3.9 and
`φ_d(−τ) = φ_d(τ)`, MOM2's covariance bound at small scales). With `P(Y_k ≥ δ i.o.) ≥ 1 − ε`, `F_∞ = ∞` a.s. at start `0`;
every start by translation, Fubini over `y` and the Markov property at time 1 (additivity on `Λ`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ} {γ : ℝ}

/-- **Variance of the large-scale sphere averages**: `Var(h_c(0) − h_1(0)) ≤ log c + C₀` for `c ≥ 1`. -/
theorem exists_variance_sphereAvg_le (hd : 2 ≤ d) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ c : ℝ, 1 ≤ c →
      Var[fun g : DistRd d => sphereAvg g c 0 - sphereAvg g 1 0; normLGFLaw d] ≤ Real.log c + C₀ := by
  have := isProbabilityMeasure_normLGFLaw hd
  have hn := isNormalizedLGF_normLGFLaw hd
  obtain ⟨c₀, hc₀, hb⟩ := (momFieldFacts hd (normLGFLaw d) id hn).2 0
  refine ⟨c₀, hc₀, fun c hc => ?_⟩
  have hc0 : 0 < c := lt_of_lt_of_le one_pos hc
  have hlog : 0 ≤ Real.log c := Real.log_nonneg hc
  have h1 := hn.1.variance_sphereAvg_exp_sub_one hd (0 : Rd d) (-Real.log c)
  have h2 := hn.1.variance_sphereAvg_exp_sub_one hd (0 : Rd d) (Real.log c)
  rw [neg_neg, Real.exp_log hc0, abs_neg] at h1
  rw [Real.exp_neg, Real.exp_log hc0] at h2
  simp only [id] at h1 h2
  rw [h1, ← h2]
  have hm : Measurable fun g : DistRd d => sphereAvg g c⁻¹ 0 - sphereAvg g 1 0 :=
    (measurable_sphereAvg_comp (h := id) measurable_id _ _).sub (measurable_sphereAvg_comp (h := id) measurable_id _ _)
  rw [← covariance_self hm.aemeasurable]
  have hae : (fun g : DistRd d => sphereAvg g c⁻¹ 0) =ᵐ[normLGFLaw d]
      fun g => sphereAvg g c⁻¹ 0 - sphereAvg g 1 0 := ae_sphereAvg_eq_sub_normalized (h := id) hn c⁻¹ (0 : Rd d)
  rw [covariance_congr_ae hae.symm hae.symm]
  have hb' := hb c⁻¹ (inv_pos.2 hc0) (inv_le_one_of_one_le₀ hc) 0 0 (by simp) (by simp)
  simp only [id, sub_self, norm_zero, max_eq_left (inv_pos.2 hc0).le, one_div, inv_inv] at hb'
  linarith [(abs_le.1 hb').2]

/-- `L_k = (k+1)²`, the logarithm of the `k`-th scale. -/
noncomputable def logScale (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ 2

theorem one_le_logScale (k : ℕ) : 1 ≤ logScale k := by
  unfold logScale; nlinarith [show (0 : ℝ) ≤ k from k.cast_nonneg]

/-- **Borel–Cantelli**: a.s., eventually `h_{e^{L_k}}(0) ≥ −a L_k` (any `a > 0`). -/
theorem ae_eventually_sphereAvg_ge (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ g ∂(normLGFLaw d), ∀ᶠ k in atTop, -(a * logScale k) ≤ sphereAvg g (Real.exp (logScale k)) 0 := by
  have := isProbabilityMeasure_normLGFLaw hd
  have hn := isNormalizedLGF_normLGFLaw hd
  obtain ⟨C₀, hC₀, hvar⟩ := exists_variance_sphereAvg_le hd
  set s : ℕ → Set (DistRd d) := fun k => {g | sphereAvg g (Real.exp (logScale k)) 0 < -(a * logScale k)} with hsdef
  set B : ℝ := (1 + C₀) / a ^ 2 with hB
  have hs : ∀ k, normLGFLaw d (s k) ≤ ENNReal.ofReal (B / ((k : ℝ) + 1) ^ 2) := by
    intro k
    set c := Real.exp (logScale k) with hcdef
    have hL1 := one_le_logScale k
    have hc1 : 1 ≤ c := Real.one_le_exp (by linarith)
    set Y : DistRd d → ℝ := fun g => sphereAvg g c 0 - sphereAvg g 1 0 with hYdef
    have hG := hn.1.hasGaussianLaw_sphereAvg_sub hd (Real.exp_pos (logScale k)) one_pos (0 : Rd d) 0
    have hY2 : MemLp Y 2 (normLGFLaw d) := hG.1.memLp_two
    have hmean : ∫ g, Y g ∂(normLGFLaw d) = 0 := hG.2
    have hL : 0 < a * logScale k := mul_pos ha (by linarith)
    have hcheb := meas_ge_le_variance_div_sq hY2 hL
    rw [hmean] at hcheb
    have hsub : s k ≤ᵐ[normLGFLaw d] {g | a * logScale k ≤ |Y g - 0|} := by
      filter_upwards [hn.2] with g hg hgs
      have hg' : sphereAvg g 1 0 = 0 := hg
      change sphereAvg g c 0 < -(a * logScale k) at hgs
      show a * logScale k ≤ |sphereAvg g c 0 - sphereAvg g 1 0 - 0|
      rw [hg', sub_zero, sub_zero]
      exact (by linarith : a * logScale k ≤ -sphereAvg g c 0).trans (neg_le_abs _)
    refine (measure_mono_ae hsub).trans (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
    have hv := hvar c hc1
    rw [hcdef, Real.log_exp] at hv
    have hLk : logScale k = ((k : ℝ) + 1) ^ 2 := rfl
    rw [← hLk]
    have hden : 0 < (a * logScale k) ^ 2 := by positivity
    calc variance Y (normLGFLaw d) / (a * logScale k) ^ 2 ≤ (logScale k + C₀) / (a * logScale k) ^ 2 :=
          div_le_div_of_nonneg_right hv hden.le
      _ ≤ B / logScale k := by
          rw [hB, div_div, div_le_div_iff₀ hden (by positivity)]
          nlinarith [mul_nonneg hC₀ (show (0 : ℝ) ≤ logScale k - 1 by linarith), sq_nonneg a,
            mul_pos (pow_pos ha 2) (show (0 : ℝ) < logScale k by linarith)]
  have hsumm : Summable fun k : ℕ => B / ((k : ℝ) + 1) ^ 2 := by
    have h := ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left B
    refine h.congr fun k => ?_
    push_cast; ring
  have hB0 : 0 ≤ B := by positivity
  have hsum : ∑' k, normLGFLaw d (s k) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hs)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsumm]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with g hg
  filter_upwards [hg] with k hk
  simp only [hsdef, Set.mem_ofPred_eq, not_lt] at hk
  exact hk

/-- The scales `c_k = e^{L_k}`. -/
noncomputable def scaleK (k : ℕ) : ℝ≥0 := ⟨Real.exp (logScale k), (Real.exp_pos _).le⟩

theorem scaleK_pos (k : ℕ) : 0 < scaleK k := by
  show (0 : ℝ) < Real.exp (logScale k); exact Real.exp_pos _

/-- `{(h, B) : F_h[B] → ∞}` (divergence along integer times). -/
def divSet (d : ℕ) (γ : ℝ) : Set (DistRd d × BrownianPath d) :=
  {q | ∀ n : ℕ, ∃ m : ℕ, (n : ℝ≥0∞) < pcafClock (lbmGMC d γ q.1) q.2 m}

theorem measurableSet_divSet (hd : 2 ≤ d) : MeasurableSet (divSet d γ) := by
  have hm : ∀ t, Measurable fun q : DistRd d × BrownianPath d => pcafClock (lbmGMC d γ q.1) q.2 t := fun t =>
    measurable_pcafClock_family (M := lbmGMC d γ) (measurable_lbmGMC d γ)
      (fun g => isLocallyFiniteMeasure_canonGMC hd _ g) t
  have e : divSet d γ = ⋂ n : ℕ, ⋃ m : ℕ, {q | (n : ℝ≥0∞) < pcafClock (lbmGMC d γ q.1) q.2 m} := by
    ext q; simp [divSet]
  rw [e]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => measurableSet_lt measurable_const (hm _)

/-- `(h, B) ↦ F_h[B](1)` is a.s. positive (Theorem 5.12 (B3)). -/
theorem ae_pcafClock_one_pos (hγ : Subcritical d γ) (hF : MomFieldFacts d)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ)) :
    ∀ᵐ q ∂((normLGFLaw d).prod (bm (0 : Euc d))), 0 < pcafClock (lbmGMC d γ q.1) q.2 1 := by
  have hd := hγ.two_le
  have := isProbabilityMeasure_normLGFLaw hd
  have hm : Measurable fun q : DistRd d × BrownianPath d => pcafClock (lbmGMC d γ q.1) q.2 1 :=
    measurable_pcafClock_family (M := lbmGMC d γ) (measurable_lbmGMC d γ)
      (fun g => isLocallyFiniteMeasure_canonGMC hd _ g) 1
  rw [Measure.ae_prod_iff_ae_ae (p := fun q => 0 < pcafClock (lbmGMC d γ q.1) q.2 1)
    (measurableSet_lt measurable_const hm)]
  filter_upwards [ae_strictMono_pcafClock hγ hF hL1] with g hg
  filter_upwards [hg 0] with b hb
  have h := hb (show (0 : ℝ≥0) < 1 from one_pos)
  rwa [PCAF.pcafClock_zero] at h

/-- For every `ε > 0` there is `δ > 0` with `𝐏(F_1 < δ) ≤ ε`. -/
theorem exists_delta (hγ : Subcritical d γ) (hF : MomFieldFacts d)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ δ ≠ ⊤ ∧
      ((normLGFLaw d).prod (bm (0 : Euc d))) {q | pcafClock (lbmGMC d γ q.1) q.2 1 < δ} ≤ ε := by
  have hd := hγ.two_le
  have := isProbabilityMeasure_normLGFLaw hd
  set μ := (normLGFLaw d).prod (bm (0 : Euc d))
  have hm : Measurable fun q : DistRd d × BrownianPath d => pcafClock (lbmGMC d γ q.1) q.2 1 :=
    measurable_pcafClock_family (M := lbmGMC d γ) (measurable_lbmGMC d γ)
      (fun g => isLocallyFiniteMeasure_canonGMC hd _ g) 1
  set A : ℕ → Set (DistRd d × BrownianPath d) := fun n => {q | pcafClock (lbmGMC d γ q.1) q.2 1 < ((n : ℝ≥0∞) + 1)⁻¹}
  have hanti : Antitone A := by
    intro m n hmn q hq
    have hq' : pcafClock (lbmGMC d γ q.1) q.2 1 < ((n : ℝ≥0∞) + 1)⁻¹ := hq
    show pcafClock (lbmGMC d γ q.1) q.2 1 < ((m : ℝ≥0∞) + 1)⁻¹
    refine lt_of_lt_of_le hq' ?_
    gcongr
  have hlim := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (measurableSet_lt hm measurable_const).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have hnull : μ (⋂ n, A n) = 0 := by
    refine measure_mono_null (fun q hq => ?_) (measure_eq_zero_iff_ae_notMem.2 (ae_pcafClock_one_pos hγ hF hL1 |>.mono
      fun q hq => fun h : q ∈ {q : DistRd d × BrownianPath d | pcafClock (lbmGMC d γ q.1) q.2 1 = 0} => hq.ne' h))
    simp only [mem_iInter, A, Set.mem_ofPred_eq] at hq
    show pcafClock (lbmGMC d γ q.1) q.2 1 = 0
    by_contra hne
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hne
    have h1 : ((n : ℝ≥0∞) + 1)⁻¹ ≤ (n : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.2 le_self_add
    exact lt_irrefl _ ((hq n).trans_le h1 |>.trans hn)
  rw [hnull] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (ge_mem_nhds hε)).exists
  exact ⟨((n : ℝ≥0∞) + 1)⁻¹, ENNReal.inv_ne_zero.2 (by simp), ENNReal.inv_ne_top.2 (by simp), hn⟩

theorem scaleK_coe (k : ℕ) : ((scaleK k : ℝ≥0) : ℝ) = Real.exp (logScale k) := rfl

theorem tendsto_logScale : Tendsto logScale atTop atTop := by
  refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
  unfold logScale; nlinarith [show (0 : ℝ) ≤ k from k.cast_nonneg]

/-- **Theorem 5.12 (B4) at start `0`**, annealed: `𝐏`-a.s. `F_h[B] → ∞`. -/
theorem ae_divSet_zero (hγ : Subcritical d γ) (hF : MomFieldFacts d)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ)) :
    ∀ᵐ q ∂((normLGFLaw d).prod (bm (0 : Euc d))), q ∈ divSet d γ := by
  have hd := hγ.two_le
  have := isProbabilityMeasure_normLGFLaw hd
  have hn := isNormalizedLGF_normLGFLaw hd
  set μ := (normLGFLaw d).prod (bm (0 : Euc d)) with hμ
  have hα : 0 < GMCTilings.alpha d γ := hγ.alpha_pos
  have hQ : 0 < GMCTilings.coupling d γ := by have := hγ.coupling_gt_two; linarith
  set U := LinearIsometryEquiv.refl ℝ (Euc d) with hU
  set T : ℕ → DistRd d × BrownianPath d → DistRd d × BrownianPath d :=
    fun k => Prod.map (simNorm (scaleK k) U 0) (simPullPath (scaleK k) U 0) with hTdef
  have hT : ∀ k, Measurable (T k) := fun k => (measurable_simNorm _ _ _).prodMap (measurable_simPullPath _ _ _)
  have hTmap : ∀ k, μ.map (T k) = μ := fun k => map_prod_scale hd (scaleK_pos k)
  have hmF : Measurable fun q : DistRd d × BrownianPath d => pcafClock (lbmGMC d γ q.1) q.2 1 :=
    measurable_pcafClock_family (M := lbmGMC d γ) (measurable_lbmGMC d γ)
      (fun g => isLocallyFiniteMeasure_canonGMC hd _ g) 1
  have hid : ∀ᵐ q ∂μ, ∀ k, pcafClock (lbmGMC d γ q.1) q.2 ((scaleK k) ^ 2 * 1) =
      ENNReal.ofReal (((scaleK k : ℝ≥0) : ℝ) ^ (GMCTilings.alpha d γ * GMCTilings.coupling d γ) *
        Real.exp (GMCTilings.alpha d γ * sphereAvg q.1 (scaleK k) 0)) *
        pcafClock (lbmGMC d γ (T k q).1) (T k q).2 1 := by
    rw [ae_all_iff]; intro k
    filter_upwards [lbm_a9_clock (h := id) hγ hF hL1 (scaleK_pos k) U 0 0 hn] with q hq
    exact (hq 1).2
  have hBC : ∀ᵐ q ∂μ, ∀ᶠ k in atTop,
      -((GMCTilings.coupling d γ / 2) * logScale k) ≤ sphereAvg q.1 (Real.exp (logScale k)) 0 := by
    have h := ae_eventually_sphereAvg_ge (d := d) hd (half_pos hQ)
    have hmap : μ.map Prod.fst = normLGFLaw d := by rw [hμ, Measure.map_fst_prod, measure_univ, one_smul]
    rw [← hmap] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  rw [ae_iff]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  rw [zero_add]
  obtain ⟨δ, hδ0, hδtop, hδ⟩ := exists_delta hγ hF hL1 (ε := (ε : ℝ≥0∞)) (by exact_mod_cast hε)
  set E : ℕ → Set (DistRd d × BrownianPath d) := fun k =>
    T k ⁻¹' {q | δ ≤ pcafClock (lbmGMC d γ q.1) q.2 1} with hEdef
  have hEc : ∀ k, μ (E k)ᶜ ≤ ε := by
    intro k
    have e : (E k)ᶜ = T k ⁻¹' {q | pcafClock (lbmGMC d γ q.1) q.2 1 < δ} := by
      ext q; simp [hEdef, not_le]
    rw [e, ← Measure.map_apply (hT k) (measurableSet_lt hmF measurable_const), hTmap k]
    exact hδ
  set G : Set (DistRd d × BrownianPath d) := ⋂ N : ℕ, ⋃ k : ℕ, ⋃ (_ : N ≤ k), E k with hGdef
  have hGc : μ Gᶜ ≤ ε := by
    have hc : Gᶜ = ⋃ N : ℕ, ⋂ k : ℕ, ⋂ (_ : N ≤ k), (E k)ᶜ := by
      simp only [hGdef, compl_iInter, compl_iUnion]
    rw [hc]
    have hmono : Monotone fun N : ℕ => ⋂ k : ℕ, ⋂ (_ : N ≤ k), (E k)ᶜ := by
      intro M N h q hq
      simp only [mem_iInter] at hq ⊢
      exact fun k hk => hq k (h.trans hk)
    rw [hmono.measure_iUnion]
    exact iSup_le fun N => (measure_mono (iInter₂_subset N le_rfl)).trans (hEc N)
  have hlimK : Tendsto (fun k : ℕ => ENNReal.ofReal (Real.exp (GMCTilings.alpha d γ * GMCTilings.coupling d γ *
      logScale k / 2)) * δ) atTop (𝓝 ⊤) := by
    have h1 : Tendsto (fun k : ℕ => GMCTilings.alpha d γ * GMCTilings.coupling d γ * logScale k / 2) atTop atTop :=
      (tendsto_logScale.const_mul_atTop (mul_pos hα hQ)).atTop_div_const two_pos
    have h2 := ENNReal.tendsto_ofReal_atTop.comp (Real.tendsto_exp_atTop.comp h1)
    have h3 := ENNReal.Tendsto.mul_const h2 (Or.inr hδtop)
    rwa [ENNReal.top_mul hδ0] at h3
  have hsub : {q | ¬ q ∈ divSet d γ} ≤ᵐ[μ] Gᶜ := by
    filter_upwards [hid, hBC] with q hq hbc hnd hG
    apply hnd
    intro n
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (hbc.and ((ENNReal.tendsto_nhds_top_iff_nat.1 hlimK) n))
    obtain ⟨k, hk, hkE⟩ : ∃ k, K₀ ≤ k ∧ q ∈ E k := by
      have := mem_iInter.1 hG K₀
      simp only [mem_iUnion] at this
      obtain ⟨k, hk, hkE⟩ := this
      exact ⟨k, hk, hkE⟩
    obtain ⟨hX, hnk⟩ := hK₀ k hk
    refine ⟨⌈(((scaleK k) ^ 2 : ℝ≥0) : ℝ)⌉₊, ?_⟩
    have hreal : Real.exp (GMCTilings.alpha d γ * GMCTilings.coupling d γ * logScale k / 2) ≤
        ((scaleK k : ℝ≥0) : ℝ) ^ (GMCTilings.alpha d γ * GMCTilings.coupling d γ) *
          Real.exp (GMCTilings.alpha d γ * sphereAvg q.1 (scaleK k) 0) := by
      rw [scaleK_coe, ← Real.exp_mul, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hX hα.le
      nlinarith
    calc (n : ℝ≥0∞) < ENNReal.ofReal (Real.exp (GMCTilings.alpha d γ * GMCTilings.coupling d γ *
          logScale k / 2)) * δ := hnk
      _ ≤ ENNReal.ofReal (((scaleK k : ℝ≥0) : ℝ) ^ (GMCTilings.alpha d γ * GMCTilings.coupling d γ) *
            Real.exp (GMCTilings.alpha d γ * sphereAvg q.1 (scaleK k) 0)) *
            pcafClock (lbmGMC d γ (T k q).1) (T k q).2 1 := by
          gcongr
          exact hkE
      _ = pcafClock (lbmGMC d γ q.1) q.2 ((scaleK k) ^ 2 * 1) := (hq k).symm
      _ ≤ pcafClock (lbmGMC d γ q.1) q.2 ⌈(((scaleK k) ^ 2 : ℝ≥0) : ℝ)⌉₊ := by
          have : IsLocallyFiniteMeasure (lbmGMC d γ q.1) :=
            isLocallyFiniteMeasure_canonGMC hd (GMCTilings.alpha d γ) q.1
          refine PCAF.monotone_pcafClock (ν := lbmGMC d γ q.1) _ ?_
          rw [mul_one, ← NNReal.coe_le_coe, NNReal.coe_natCast]
          exact Nat.le_ceil _
  calc μ {q | ¬ q ∈ divSet d γ} ≤ μ Gᶜ := measure_mono_ae hsub
    _ ≤ ε := hGc

/-- Fubini over the start (`refLaw`), for any jointly measurable event (as `ae_ae_refLaw_posSet`). -/
theorem ae_ae_refLaw_of (hd : 2 ≤ d) {S : Set (DistRd d × BrownianPath d)} (hS : MeasurableSet S)
    (hstart : ∀ y : Euc d, ∀ᵐ g ∂(normLGFLaw d), ∀ᵐ b ∂(bm y), (g, b) ∈ S) :
    ∀ᵐ g ∂(normLGFLaw d), ∀ᵐ y ∂(GMCTilings.refLaw d), ∀ᵐ b ∂(bm y), (g, b) ∈ S := by
  have := isProbabilityMeasure_normLGFLaw hd
  set Φ : DistRd d × Euc d → ℝ≥0∞ := fun p =>
    ∫⁻ ω, (S)ᶜ.indicator 1 (p.1, GMCTilings.pathFrom p.2 ω) ∂(euclideanWienerLaw d) with hΦdef
  have hΦm : Measurable Φ := by
    refine Measurable.lintegral_prod_right' (f := fun q : (DistRd d × Euc d) × BrownianPath d =>
      (S)ᶜ.indicator 1 (q.1.1, GMCTilings.pathFrom q.1.2 q.2)) ?_
    exact (measurable_one.indicator hS.compl).comp ((measurable_fst.comp measurable_fst).prodMk
      (GMCTilings.measurable_pathFrom_uncurry.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have hΦ : ∀ g y, Φ (g, y) = bm y {b | (g, b) ∉ S} := by
    intro g y
    have hm : MeasurableSet {b : BrownianPath d | (g, b) ∉ S} := (measurable_prodMk_left hS).compl
    rw [bm_eq_map_pathFrom', Measure.map_apply (GMCTilings.measurable_pathFrom y) hm, ← lintegral_indicator_one
      ((GMCTilings.measurable_pathFrom y) hm)]
    rfl
  have h1 : ∀ y, ∫⁻ g, Φ (g, y) ∂(normLGFLaw d) = 0 := fun y => by
    have hm1 : Measurable fun g => Φ (g, y) := hΦm.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_eq_zero_iff hm1]
    filter_upwards [hstart y] with g hg
    rw [hΦ, Pi.zero_apply]
    exact ae_iff.1 hg
  have h2 : ∫⁻ g, ∫⁻ y, Φ (g, y) ∂(GMCTilings.refLaw d) ∂(normLGFLaw d) = 0 := by
    rw [lintegral_lintegral_swap (f := fun g y => Φ (g, y)) hΦm.aemeasurable]
    exact (lintegral_congr fun y => h1 y).trans lintegral_zero
  have h3 := (lintegral_eq_zero_iff (Measurable.lintegral_prod_right' (f := fun q : DistRd d × Euc d => Φ q) hΦm)).1 h2
  filter_upwards [h3] with g hg
  have h4 := (lintegral_eq_zero_iff (hΦm.comp (measurable_const.prodMk measurable_id))).1 hg
  filter_upwards [h4] with y hy
  have : bm y {b | (g, b) ∉ S} = 0 := by rw [← hΦ]; exact hy
  exact ae_iff.2 this


/-- **(B4), every fixed start `y`** (translation, `c = 1`, `z = y`). -/
theorem ae_ae_divSet_start (hγ : Subcritical d γ) (hF : MomFieldFacts d)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ)) (y : Euc d) :
    ∀ᵐ g ∂(normLGFLaw d), ∀ᵐ b ∂(bm y), (g, b) ∈ divSet d γ := by
  have hd := hγ.two_le
  have := isProbabilityMeasure_normLGFLaw hd
  have hn := isNormalizedLGF_normLGFLaw hd
  set U := LinearIsometryEquiv.refl ℝ (Euc d) with hU
  set T := Prod.map (simNorm (1 : ℝ≥0) U y) (simPullPath (1 : ℝ≥0) U y) with hTdef
  have hT : Measurable T := (measurable_simNorm _ _ _).prodMap (measurable_simPullPath _ _ _)
  have hpull : simPullPath (1 : ℝ≥0) U y = GMCTilings.scalePath y 1 := by
    funext b; ext t
    simp only [simPullPath, GMCTilings.scalePath_apply, ContinuousMap.coe_mk]
    rfl
  have hmap : ((normLGFLaw d).prod (bm y)).map T = (normLGFLaw d).prod (bm (0 : Euc d)) := by
    rw [hTdef, ← Measure.map_prod_map _ _ (measurable_simNorm _ _ _) (measurable_simPullPath _ _ _)]
    congr 1
    · have := hn.map_simNorm hd one_pos U y
      simpa using this
    · rw [hpull, bm_map_scalePath y y one_pos]; simp
  have h0 := ae_divSet_zero hγ hF hL1
  rw [← hmap] at h0
  have hT0 := ae_of_ae_map hT.aemeasurable h0
  have hae := lbm_a9_clock (h := id) hγ hF hL1 one_pos U y y hn
  have hprod : ∀ᵐ q ∂((normLGFLaw d).prod (bm y)), q ∈ divSet d γ := by
    filter_upwards [hT0, hae] with q hq he
    have hlf : IsLocallyFiniteMeasure (lbmGMC d γ q.1) := isLocallyFiniteMeasure_canonGMC hd _ q.1
    have hlf' : IsLocallyFiniteMeasure (lbmGMC d γ (T q).1) := isLocallyFiniteMeasure_canonGMC hd _ (T q).1
    have hdiv : Tendsto (pcafClock (lbmGMC d γ (T q).1) (T q).2) atTop (𝓝 ⊤) :=
      (tendsto_pcafClock_iff (ν := lbmGMC d γ (T q).1)).2 hq
    set K := ENNReal.ofReal (((1 : ℝ≥0) : ℝ) ^ (GMCTilings.alpha d γ * GMCTilings.coupling d γ) *
      Real.exp (GMCTilings.alpha d γ * sphereAvg (id q.1) (1 : ℝ≥0) y)) with hK
    have hK0 : K ≠ 0 := (ENNReal.ofReal_pos.2 (mul_pos (Real.rpow_pos_of_pos one_pos _) (Real.exp_pos _))).ne'
    have e : pcafClock (lbmGMC d γ q.1) q.2 = fun t => K * pcafClock (lbmGMC d γ (T q).1) (T q).2 t := by
      funext t
      have := (he t).2
      simp only [one_pow, one_mul, id] at this
      exact this
    have h2 : Tendsto (pcafClock (lbmGMC d γ q.1) q.2) atTop (𝓝 ⊤) := by
      rw [e]
      have hKt : K ≠ ⊤ := ENNReal.ofReal_ne_top
      have := ENNReal.Tendsto.const_mul (a := K) hdiv (Or.inr hKt)
      rwa [ENNReal.mul_top hK0] at this
    exact (tendsto_pcafClock_iff (ν := lbmGMC d γ q.1)).1 h2
  exact Measure.ae_ae_of_ae_prod hprod

/-- **Theorem 5.12 (B4)**: a.s. in the field, from every start, `F → ∞` (discharges `ClockDivergeInput`). -/
theorem clockDivergeInput (hγ : Subcritical d γ) (hF : MomFieldFacts d)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ)) :
    ClockDivergeInput d γ := by
  have hd := hγ.two_le
  have := isProbabilityMeasure_normLGFLaw hd
  have hn := isNormalizedLGF_normLGFLaw hd
  filter_upwards [ae_ae_refLaw_of hd (measurableSet_divSet (γ := γ) hd) (ae_ae_divSet_start hγ hF hL1),
    ae_isKatoPB_lbmGMC hγ hF hL1 hn] with g hg hK x
  set ν := lbmGMC d γ g with hν
  have hlf : IsLocallyFiniteMeasure ν := hK.1
  have hE : MeasurableSet {b : BrownianPath d | (g, b) ∈ divSet d γ} :=
    measurable_prodMk_left (measurableSet_divSet hd)
  have hy : ∀ᵐ y ∂GMCTilings.refLaw d, ∀ᵐ ω ∂euclideanWienerLaw d,
      GMCTilings.pathFrom y ω ∈ {b : BrownianPath d | (g, b) ∈ divSet d γ} := by
    filter_upwards [hg] with y hy
    rw [bm_eq_map_pathFrom'] at hy
    exact ae_of_ae_map (GMCTilings.measurable_pathFrom y).aemeasurable hy
  have hsh := GMCTilings.ae_shift_of_ae_refLaw hE hy x (s := 1) one_pos
  have hex : ∀ᵐ ω ∂euclideanWienerLaw d, GMCTilings.ClockExists ν (GMCTilings.pathFrom x ω) := by
    have h := PCAF.ae_clockExists hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hK x
    rw [bm_eq_map_pathFrom'] at h
    exact ae_of_ae_map (GMCTilings.measurable_pathFrom x).aemeasurable h
  have hS : ∀ᵐ b ∂(bm x), b ∈ {b : BrownianPath d | (g, b) ∈ divSet d γ} := by
    rw [bm_eq_map_pathFrom']
    refine (ae_map_iff (GMCTilings.measurable_pathFrom x).aemeasurable hE).2 ?_
    filter_upwards [hsh, hex] with ω hω hcl n
    obtain ⟨m, hm⟩ := hω n
    refine ⟨m + 1, lt_of_lt_of_le hm ?_⟩
    have e : ((m + 1 : ℕ) : ℝ≥0) = 1 + m := by push_cast; ring
    rw [e, PCAF.ClockExists.pcafClock_add hcl]
    exact le_add_self
  filter_upwards [hS] with b hb
  exact (tendsto_pcafClock_iff (ν := ν)).2 hb

end LBMHigherDim
