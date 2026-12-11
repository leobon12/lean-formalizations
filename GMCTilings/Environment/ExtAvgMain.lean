import GMCTilings.Environment.ExtAvgVersion

/-!
# T5 Theorem 6.5, Steps 4 and 5: `ExteriorAveragesInput`

* `avg_eq_integral`: the Cesàro average of the blocks is `T⁻¹ ∫_0^T G(θ_{X_u} ω) du`;
* `abs_avg_sub_btrue_le` (**Step 5**, along a good path): `|A_T G - A^{ext,R}_T G| ≤ 2 C T⁻¹ D_R(∞)` and `|A^{ext,R}_T G| ≤ C`, with
  `D_R(∞) = ∫_0^∞ (1 - χ_R(X_u)) du < ∞` by (6.10) and (6.11);
* `exteriorAverages_of`: the exterior averages property for a cone with its process, by dominated convergence (twice);
* **`exteriorAveragesInput : ExteriorAveragesInput`**.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Finset
open scoped ENNReal NNReal

namespace GMCTilings.Environment

open GMCTilings GMCTilings.Voronoi BouRabeeGwynne HigherDimLQGMetric ParameterizedWalk
open GMCTilings.Forgetting (aeSigma le_aeSigma)

variable {d : ℕ}

section Path

variable {Ω : Type} [MeasurableSpace Ω] {γ : ℝ} {h : Ω → DistRd d} {N : Ω → Config (Euc d)} {R k : ℕ}

/-- The Cesàro average of the blocks as a time average. -/
lemma avg_eq_integral (hh : Measurable h) (hg : Measurable (gmc (alpha d γ) : DistRd d → Measure (Euc d)))
    (hN : Measurable N) {G : EnvPair d → ℝ} (hG : Measurable G) {C : ℝ} (hC : ∀ p, |G p| ≤ C) (x : Ω × BrownianPath d)
    (n : ℕ) : ∑ j ∈ range n, blockAvg γ h N G x j = ∫ u in (0 : ℝ)..n, G (envLBM γ h N u.toNNReal x) := by
  set f : ℝ → ℝ := fun t => G (envLBM γ h N t.toNNReal x) with hf
  have hfm : Measurable f := by
    have h1 := measurable_envAt_uncurry hh hg hN
    exact hG.comp (Measurable.comp (g := fun q : ℝ≥0 × (Ω × BrownianPath d) => envLBM γ h N q.1 q.2)
      (f := fun t : ℝ => (t.toNNReal, x)) h1 (measurable_real_toNNReal.prodMk measurable_const))
  have hint : ∀ a b : ℝ, IntervalIntegrable f volume a b := intervalIntegrable_of_bound hfm (fun u => hC _)
  have := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f) (a := fun j : ℕ => (j : ℝ)) (n := n)
    fun k _ => hint _ _
  simp only [Nat.cast_zero, Nat.cast_succ] at this
  exact this

lemma abs_avg_le {G : EnvPair d → ℝ} {C : ℝ} (hC : ∀ p, |G p| ≤ C) (x : Ω × BrownianPath d) (n : ℕ) :
    |(n : ℝ)⁻¹ * ∑ j ∈ range n, blockAvg γ h N G x j| ≤ C := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (0, 0))
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp [hn, hC0]
  · rw [abs_mul, abs_inv, Nat.abs_cast]
    have h1 : |∑ j ∈ range n, blockAvg γ h N G x j| ≤ n * C := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j ∈ range n, |blockAvg γ h N G x j| ≤ ∑ _j ∈ range n, C :=
            Finset.sum_le_sum fun j _ => abs_blockAvg_le hC x j
        _ = n * C := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    calc (n : ℝ)⁻¹ * |∑ j ∈ range n, blockAvg γ h N G x j| ≤ (n : ℝ)⁻¹ * (n * C) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hn'.le)
      _ = C := by field_simp

end Path

section Good

variable {Ω : Type} [MeasurableSpace Ω] {γ : ℝ} {h : Ω → DistRd d} {N : Ω → Config (Euc d)} {R k : ℕ}

/-- **`D_R(∞) < ∞`** (T5 Lemma 6.4: (6.10) with (6.11)). -/
lemma lintegral_one_sub_chiR_lt_top (hd1 : 1 ≤ d) {ω : Ω} (hω : envOf γ h N ω ∈ goodPair d) {w : BrownianPath d}
    (htr : ∀ m : ℕ, ∫⁻ t in Ioi (0 : ℝ), (closedBall (0 : Euc d) m).indicator 1 ((lbmOf γ h (ω, w)).path t.toNNReal) < ⊤) :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (1 - chiR N R k ω ((lbmOf γ h (ω, w)).path u.toNNReal)) < ⊤ := by
  have hreg := regPair_of_mem_goodPair hd1 hω
  obtain ⟨M, hM⟩ := exists_cutN_eq_one hω.1 hreg.2.1 R k
  refine lt_of_le_of_lt (lintegral_mono fun u => ?_) (htr ⌈M⌉₊)
  by_cases hz : (lbmOf γ h (ω, w)).path u.toNNReal ∈ closedBall (0 : Euc d) (⌈M⌉₊ : ℝ)
  · rw [indicator_of_mem hz, Pi.one_apply]
    exact ENNReal.ofReal_le_one.2 (by linarith [chiR_nonneg (N := N) (R := R) (k := k) ω ((lbmOf γ h (ω, w)).path u.toNNReal)])
  · rw [indicator_of_notMem hz]
    have hz' : M ≤ ‖(lbmOf γ h (ω, w)).path u.toNNReal‖ := by
      rw [mem_closedBall, dist_zero_right, not_le] at hz
      exact (Nat.le_ceil M).trans hz.le
    have h1 : chiR N R k ω ((lbmOf γ h (ω, w)).path u.toNNReal) = 1 := hM _ hz'
    rw [h1, sub_self, ENNReal.ofReal_zero]

/-- **T5 Theorem 6.5, Step 5, along a good path**: `|A_T G - A^{ext,R}_T G| ≤ 2 C T⁻¹ D_R(∞)` and `|A^{ext,R}_T G| ≤ C`. -/
theorem abs_avg_sub_btrue_le (hd1 : 1 ≤ d) (hh : Measurable h)
    (hg : Measurable (gmc (alpha d γ) : DistRd d → Measure (Euc d))) (hN : Measurable N) (hk : 2 ≤ k)
    {g : (Fin (k + 1) → EnvPair d) → ℝ} (hgm : Measurable g) {C : ℝ} (hC : ∀ y, |g y| ≤ C)
    {ω : Ω} (hω : envOf γ h N ω ∈ goodPair d) {w : BrownianPath d} (hF : IsFullClock (clock (gmc (alpha d γ) (h ω)) w))
    (htr : ∀ m : ℕ, ∫⁻ t in Ioi (0 : ℝ), (closedBall (0 : Euc d) m).indicator 1 ((lbmOf γ h (ω, w)).path t.toNNReal) < ⊤) :
    ∃ D : ℝ, ∀ n : ℕ, 1 ≤ n →
      |(n : ℝ)⁻¹ * ∑ j ∈ range n, blockAvg γ h N (g ∘ locs k) (ω, w) j - btrue γ h N R k g n (ω, w)| ≤
        2 * C * (n : ℝ)⁻¹ * D ∧ |btrue γ h N R k g n (ω, w)| ≤ C := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (fun _ => (0, 0)))
  have hreg := regPair_of_mem_goodPair hd1 hω
  have hDfin := lintegral_one_sub_chiR_lt_top (R := R) (k := k) hd1 hω htr
  have hχm : Measurable fun u : ℝ => chiR N R k ω ((lbmOf γ h (ω, w)).path u.toNNReal) :=
    (measurable_chiR ω).comp (measurable_pathEval _)
  have hχb : ∀ u : ℝ, |chiR N R k ω ((lbmOf γ h (ω, w)).path u.toNNReal)| ≤ 1 := fun u => by
    rw [abs_of_nonneg (chiR_nonneg _ _)]; exact chiR_le_one _ _
  have hint1 := intervalIntegrable_of_bound hχm hχb
  set D := (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (1 - chiR N R k ω ((lbmOf γ h (ω, w)).path u.toNNReal))).toReal with hD
  have hDle : ∀ T : ℝ, 0 ≤ T → (∫ u in (0 : ℝ)..T, (1 - chiR N R k ω ((lbmOf γ h (ω, w)).path u.toNNReal))) ≤ D := by
    intro T hT
    rw [intervalIntegral.integral_of_le hT]
    have hint : IntegrableOn (fun u : ℝ => 1 - chiR N R k ω ((lbmOf γ h (ω, w)).path u.toNNReal)) (Ioc 0 T) :=
      (intervalIntegrable_const.sub (hint1 0 T)).1
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u => sub_nonneg.2 (chiR_le_one _ _)) hint.aestronglyMeasurable]
    exact ENNReal.toReal_mono hDfin.ne (lintegral_mono_set Ioc_subset_Ioi_self)
  set φ : ℝ≥0 → ℝ := fun s => occR γ h N R k (fun _ => 1) (ω, w) (clockOf γ h (ω, w) s) with hφdef
  have hφ_eq : ∀ s, φ s = ∫ u in (0 : ℝ)..(clockOf γ h (ω, w) s : ℝ), chiR N R k ω ((lbmOf γ h (ω, w)).path u.toNNReal) :=
    fun s => by simp only [hφdef, occR, mul_one]
  have hmass : ∀ s, extMassB γ h N R k (ω, w) s = ENNReal.ofReal (φ s) := fun s => by
    have := lintegral_occB (γ := γ) (h := h) (N := N) (R := R) (k := k) (ω, w) s (f := fun _ => (1 : ℝ≥0))
      measurable_const (M := 1) (fun y => by simp)
    simp only [ENNReal.coe_one, NNReal.coe_one, lintegral_one] at this
    exact this
  have hφc : Continuous φ :=
    (continuous_occR (f := fun _ => (1 : ℝ)) measurable_const (M := 1) (fun _ => by simp) (ω, w)).comp
      (continuous_clockOf (ω, w))
  have hφm : Monotone φ := by
    intro a b hab
    rw [hφ_eq, hφ_eq]
    have hFab : (clockOf γ h (ω, w) a : ℝ) ≤ clockOf γ h (ω, w) b := NNReal.coe_le_coe.2 (hF.strict.monotone hab)
    exact intervalIntegral.integral_mono_interval le_rfl (NNReal.coe_nonneg _) hFab
      (ae_of_all _ fun u => chiR_nonneg _ _) (hint1 0 _)
  have hφ0 : ∀ s, 0 ≤ φ s := fun s => by
    rw [hφ_eq]
    exact intervalIntegral.integral_nonneg (NNReal.coe_nonneg _) fun u _ => chiR_nonneg _ _
  have hφzero : φ 0 = 0 := by
    rw [hφ_eq]
    have : (clockOf γ h (ω, w) 0 : ℝ) = 0 := by simp [clockOf, hF.zero]
    rw [this, intervalIntegral.integral_same]
  have hφlower : ∀ s, (clockOf γ h (ω, w) s : ℝ) - D ≤ φ s := by
    intro s
    rw [hφ_eq]
    have e := intervalIntegral.integral_sub (intervalIntegrable_const (c := (1 : ℝ))) (hint1 0 (clockOf γ h (ω, w) s))
    beta_reduce at e
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at e
    linarith [hDle _ (NNReal.coe_nonneg (clockOf γ h (ω, w) s))]
  refine ⟨D, fun n hn => ?_⟩
  have hT : (0 : ℝ) < n := by exact_mod_cast hn
  have hex : ∃ s, (n : ℝ) ≤ φ s := by
    obtain ⟨s, hs⟩ := (tendsto_atTop.1 hF.tendsto (Real.toNNReal ((n : ℝ) + D))).exists
    refine ⟨s, ?_⟩
    have h1 : (n : ℝ) + D ≤ (clockOf γ h (ω, w) s : ℝ) := by
      have := NNReal.coe_le_coe.2 hs
      rw [Real.coe_toNNReal'] at this
      exact (le_max_left _ _).trans this
    linarith [hφlower s]
  obtain ⟨s₀, hs₀, hrat⟩ := root_of_continuous_monotone hφc hφm hφ0 (by rw [hφzero]; exact hT) hex
  have hsStar : (sStar γ h N R k n (ω, w)).toNNReal = s₀ := by
    have : sStar γ h N R k n (ω, w) = s₀ := by
      unfold sStar
      rw [show extMassB γ h N R k (ω, w) = fun s => ENNReal.ofReal (φ s) from funext hmass]
      exact hrat
    rw [this, ENNReal.toNNReal_coe]
  have hΨm : Measurable (psiG k g (extPart R (envOf γ h N ω))) :=
    Measurable.comp (g := fun p : EnvPair d × Euc d => psiG k g p.1 p.2)
      (f := fun z : Euc d => (extPart R (envOf γ h N ω), z)) (measurable_psiG hgm) (measurable_const.prodMk measurable_id)
  have hbt : btrue γ h N R k g n (ω, w) = (n : ℝ)⁻¹ * ∫ u in Ioc (0 : ℝ) (clockOf γ h (ω, w) s₀),
      chiR N R k ω ((lbmOf γ h (ω, w)).path u.toNNReal) *
        psiG k g (extPart R (envOf γ h N ω)) ((lbmOf γ h (ω, w)).path u.toNNReal) := by
    unfold btrue
    rw [hsStar, occB, integral_occM _ (measurable_chiR ω) (chiR_nonneg ω) _ hΨm]
  have hGm : Measurable fun u : ℝ => (g ∘ locs k) (envLBM γ h N u.toNNReal (ω, w)) :=
    (hgm.comp (measurable_locs k)).comp (Measurable.comp (g := fun q : ℝ≥0 × (Ω × BrownianPath d) => envLBM γ h N q.1 q.2)
      (f := fun t : ℝ => (t.toNNReal, (ω, w))) (measurable_envAt_uncurry hh hg hN)
      (measurable_real_toNNReal.prodMk measurable_const))
  have hagree : ∀ u : ℝ, 0 < chiR N R k ω ((lbmOf γ h (ω, w)).path u.toNNReal) →
      (g ∘ locs k) (envLBM γ h N u.toNNReal (ω, w)) =
        psiG k g (extPart R (envOf γ h N ω)) ((lbmOf γ h (ω, w)).path u.toNNReal) := by
    intro u hu
    show g (locs k (shiftEnv _ (envOf γ h N ω))) = g (locs k (shiftEnv _ (extPart R (envOf γ h N ω))))
    rw [locs_shiftEnv_extPart hreg hk hu]
  have hχt : (∫ u in (0 : ℝ)..(clockOf γ h (ω, w) s₀ : ℝ), chiR N R k ω ((lbmOf γ h (ω, w)).path u.toNNReal)) = n := by
    rw [← hφ_eq, hs₀]
  obtain ⟨b1, b2⟩ := pathwise_bound hχm hGm (hΨm.comp (measurable_pathEval _)) (fun u => chiR_nonneg _ _)
    (fun u => chiR_le_one _ _) (fun u => hC _) (fun u => hC _) hagree hT (NNReal.coe_nonneg _) hχt
  rw [show (n : ℝ)⁻¹ * ∑ j ∈ range n, blockAvg γ h N (g ∘ locs k) (ω, w) j =
      (n : ℝ)⁻¹ * ∫ u in (0 : ℝ)..n, (g ∘ locs k) (envLBM γ h N u.toNNReal (ω, w)) by
    rw [avg_eq_integral hh hg hN (hgm.comp (measurable_locs k)) (fun p => hC _) (ω, w) n], hbt]
  refine ⟨b1.trans ?_, b2⟩
  exact mul_le_mul_of_nonneg_left (hDle _ hT.le) (by positivity)

end Good

section Main

lemma btrue_zero {Ω : Type} [MeasurableSpace Ω] {γ : ℝ} {h : Ω → DistRd d} {N : Ω → Config (Euc d)} {R k : ℕ}
    (g : (Fin (k + 1) → EnvPair d) → ℝ) (x : Ω × BrownianPath d) : btrue γ h N R k g ((0 : ℕ) : ℝ) x = 0 := by
  simp [btrue]

/-- **T5 Theorem 6.5, Steps 4 and 5**, for a cone with its process. -/
theorem exteriorAverages_of {Ω : Type} [MeasurableSpace Ω] {γ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} {N : Ω → Config (Euc d)} (hd : 3 ≤ d) (hh : Measurable h)
    (hg : Measurable (gmc (alpha d γ) : DistRd d → Measure (Euc d))) (hN : Measurable N)
    (hfull : ∀ᵐ ω ∂P, h ω ∈ fullFields d (alpha d γ)) (hgood : ∀ᵐ ω ∂P, envOf γ h N ω ∈ goodPair d) :
    ExteriorAverages γ P h N := by
  intro R _ k hk g hgm ⟨C, hC⟩
  have hd1 : 1 ≤ d := by omega
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC fun _ => (0, 0))
  have hbt : ∀ n : ℕ, Measurable[extH P R h N] (btrue γ h N R k g n) := fun n =>
    measurable_btrue_H hd hh hN hfull hgood hgm hC n
  choose B hBm hBae using fun n : ℕ =>
    exists_measurable_ae_eq_of_aeSigma (μ := P.prod (euclideanWienerLaw d)) (hbt n)
  refine ⟨B, hBm, ?_⟩
  have hle : (extSigmaU R h N).prod (inferInstance : MeasurableSpace (BrownianPath d)) ≤
      (inferInstance : MeasurableSpace (Ω × BrownianPath d)) :=
    sup_le_sup (MeasurableSpace.comap_mono (extSigmaU_le hh hN R)) le_rfl
  have hBm' : ∀ n, Measurable (B n) := fun n => (hBm n).mono hle le_rfl
  have hAm : ∀ n : ℕ, Measurable fun x : Ω × BrownianPath d =>
      (n : ℝ)⁻¹ * ∑ j ∈ range n, blockAvg γ h N (g ∘ locs k) x j := fun n =>
    measurable_const.mul (Finset.measurable_sum _ fun j _ => measurable_blockAvg hh hg hN (hgm.comp (measurable_locs k)) j)
  set F : ℕ → Ω × BrownianPath d → ℝ≥0∞ := fun n x =>
    ‖(n : ℝ)⁻¹ * ∑ j ∈ range n, blockAvg γ h N (g ∘ locs k) x j - B n x‖ₑ with hFdef
  have hFm : ∀ n, Measurable (F n) := fun n => ((hAm n).sub (hBm' n)).enorm
  have hBae' : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ᵐ w ∂euclideanWienerLaw d, btrue γ h N R k g n (ω, w) = B n (ω, w) :=
    ae_all_iff.2 fun n => Measure.ae_ae_of_ae_prod (hBae n)
  -- the bound and the limit along good paths
  have hinner : ∀ᵐ ω ∂P, ∀ᵐ w ∂euclideanWienerLaw d,
      (∀ n, F n (ω, w) ≤ ENNReal.ofReal (2 * C)) ∧ Tendsto (fun n => F n (ω, w)) atTop (𝓝 0) := by
    filter_upwards [hfull, hgood, hBae'] with ω hω1 hω2 hω3
    obtain ⟨-, -, hfullw, -⟩ := fullFields_props hd hω1
    filter_upwards [hfullw, ae_lintegral_closedBall_lt_top hd hω1, ae_all_iff.2 hω3] with w hw1 hw2 hw3
    obtain ⟨D, hD⟩ := abs_avg_sub_btrue_le (R := R) hd1 hh hg hN hk hgm hC hω2 hw1.2 hw2
    have hFeq : ∀ n, F n (ω, w) = ENNReal.ofReal
        |(n : ℝ)⁻¹ * ∑ j ∈ range n, blockAvg γ h N (g ∘ locs k) (ω, w) j - btrue γ h N R k g n (ω, w)| := fun n => by
      simp only [hFdef]
      rw [← hw3 n, Real.enorm_eq_ofReal_abs]
    constructor
    · intro n
      rw [hFeq]
      refine ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans ?_)
      have h1 := abs_avg_le (γ := γ) (h := h) (N := N) (G := g ∘ locs k) (fun p => hC (locs k p)) (ω, w) n
      have h2 : |btrue γ h N R k g n (ω, w)| ≤ C := by
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn; rw [btrue_zero, abs_zero]; exact hC0
        · exact (hD n hn).2
      linarith
    · have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * C * (n : ℝ)⁻¹ * D)) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        refine ENNReal.tendsto_ofReal ?_
        have : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        have h2 := (this.const_mul (2 * C)).mul_const D
        simpa using h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (Eventually.of_forall fun n => bot_le) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [hFeq]
      exact ENNReal.ofReal_le_ofReal (hD n hn).1
  have hprod : ∀ n, ∫⁻ x, F n x ∂(P.prod (euclideanWienerLaw d)) =
      ∫⁻ ω, ∫⁻ w, F n (ω, w) ∂euclideanWienerLaw d ∂P := fun n => lintegral_prod _ (hFm n).aemeasurable
  have hfin : ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ],
      ∫⁻ _, ENNReal.ofReal (2 * C) ∂μ ≠ ⊤ := fun μ _ => by
    rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_ne_top
  have hout := tendsto_lintegral_of_dominated_convergence (μ := P) (F := fun n ω => ∫⁻ w, F n (ω, w) ∂euclideanWienerLaw d)
    (f := fun _ => 0) (fun _ => ENNReal.ofReal (2 * C)) (fun n => (hFm n).lintegral_prod_right')
    (fun n => by
      filter_upwards [hinner] with ω hω
      calc ∫⁻ w, F n (ω, w) ∂euclideanWienerLaw d ≤ ∫⁻ _, ENNReal.ofReal (2 * C) ∂euclideanWienerLaw d :=
            lintegral_mono_ae (hω.mono fun w hw => hw.1 n)
        _ = ENNReal.ofReal (2 * C) := by rw [lintegral_const, measure_univ, mul_one])
    (hfin P)
    (by
      filter_upwards [hinner] with ω hω
      have := tendsto_lintegral_of_dominated_convergence (μ := euclideanWienerLaw d) (F := fun n w => F n (ω, w))
        (f := fun _ => 0) (fun _ => ENNReal.ofReal (2 * C)) (fun n => (hFm n).comp measurable_prodMk_left)
        (fun n => hω.mono fun w hw => hw.1 n) (hfin _) (hω.mono fun w hw => hw.2)
      simpa using this)
  show Tendsto (fun n => ∫⁻ x, F n x ∂(P.prod (euclideanWienerLaw d))) atTop (𝓝 0)
  rw [show (fun n => ∫⁻ x, F n x ∂(P.prod (euclideanWienerLaw d))) =
    fun n => ∫⁻ ω, ∫⁻ w, F n (ω, w) ∂euclideanWienerLaw d ∂P from funext hprod]
  simpa using hout

/-- **`ExteriorAveragesInput`** (T5 Theorem 6.5, Steps 4 and 5, with Lemma 6.4 and Lemma 6.N), proved. -/
theorem exteriorAveragesInput : ExteriorAveragesInput := by
  intro d γ hγ Ω _ P _ h hc N hcox
  have hd := hγ.three_le
  have hgα : Measurable (gmc (alpha d γ) : DistRd d → Measure (Euc d)) := gmcInput.measurable_gmc d (alpha d γ)
  have hfull := ae_mem_fullFields_of_type hγ hc
  have hgood : ∀ᵐ ω ∂P, envOf γ h N ω ∈ goodPair d := by
    filter_upwards [ae_mem_goodSet massBoundsInput (ConeMass.coneMassInput_of_gmcInput gmcInput massBoundsInput) hγ hc hcox]
      with ω hω
    refine ⟨hω, fun R => ?_⟩
    have := Spec.isLocallyFiniteMeasure_gmc (alpha d γ) (h ω)
    exact (isCompact_closedBall (0 : Euc d) (R : ℝ)).measure_lt_top (μ := gmc (alpha d γ) (h ω)) |>.ne
  exact exteriorAverages_of hd hc.measurable hgα hcox.measurable hfull hgood

end Main

end GMCTilings.Environment
