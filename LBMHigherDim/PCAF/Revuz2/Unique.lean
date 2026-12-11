import LBMHigherDim.PCAF.Unconditional

/-!
# Theorem 5.12: uniqueness among strict PCAFs satisfying (5.6) (blueprint L2, Theorem 5.12, notes R3-d)

For `ν ∈ 𝒦_pb`, a PCAF `A` in the strict sense satisfying (5.6) (`HasGreenMartingale A ν`) equals `F^ν` `P_x`-a.s., for every
`x` (`ae_eq_pcafClock_of_isStrictPCAF`). This is the uniqueness clause of target (a1).

* `stoppedVersion A R`: the measurable version of the stopped PCAF, `A^R_t = sup{A_q : q ∈ ℚ, 0 ≤ q < t, q < τ_R}`; it is
  `𝓕⁺_t`-measurable for EVERY path (`measurable_stoppedVersion`) and equals `A_{t∧τ_R}` on the defining set (left-continuity;
  `stoppedVersion_eq`). (The blueprint's dyadic `limsup_n A_{q_n}` is replaced by this supremum over rational times.)
* `isEnergyPair_stoppedVersion`: `A^R` satisfies the hypotheses of Lemma L2.8 with potential `g_R[ν](B_t) 1{t<τ_R}`: the
  Markov identity `E_x[Z (A^R_∞ − A^R_t)] = E_x[Z g_R[ν](B_t)1{t<τ_R}]` comes from (5.6) with `t → ∞` (monotone convergence for
  `A`, dominated convergence for the bounded `g_R[ν]`, which vanishes at `B_{τ_R}`), then simple functions.
* Theorem L2.10(c) (`ae_eq_killedF_of_isEnergyPair`) gives `A_{·∧τ_R} = F_{·∧τ_R}`; `R → ∞`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim.PCAF

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ}

open Classical in
/-- The measurable version of `A_{t∧τ_R}`: `sup {A_q : q ∈ ℚ, 0 ≤ q < t, q < τ_R}`. -/
noncomputable def stoppedVersion (A : BrownianPath d → ℝ≥0 → ℝ≥0∞) (R : ℝ) (ω : BrownianPath d) (t : ℝ≥0) : ℝ≥0∞ :=
  ⨆ q : ℚ, if 0 ≤ q ∧ (q : ℝ) < t ∧ (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < exitBall R ω then A ω (q : ℝ).toNNReal else 0

theorem measurable_stoppedVersion {A : BrownianPath d → ℝ≥0 → ℝ≥0∞}
    (hA : ∀ t, Measurable[pathSigmaPlus d t] fun ω => A ω t) (R : ℝ) (t : ℝ≥0) :
    Measurable[pathSigmaPlus d t] fun ω => stoppedVersion A R ω t := by
  classical
  refine Measurable.iSup fun q => ?_
  by_cases hq : 0 ≤ q ∧ (q : ℝ) < t
  · have hqt : (q : ℝ).toNNReal ≤ t := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by exact_mod_cast hq.1)]; exact hq.2.le
    have hle : pathSigma d (q : ℝ).toNNReal ≤ pathSigmaPlus d t :=
      (LBMHigherDim.pathSigma_le_pathSigmaPlus d _).trans (LBMHigherDim.pathSigmaPlus_mono hqt)
    have hS : MeasurableSet[pathSigmaPlus d t]
        {ω : BrownianPath d | (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < exitBall R ω} :=
      hle _ (measurableSet_lt_exitBall R _)
    have e : (fun ω => if 0 ≤ q ∧ (q : ℝ) < t ∧ (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < exitBall R ω
        then A ω (q : ℝ).toNNReal else 0) = fun ω =>
        if (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < exitBall R ω then A ω (q : ℝ).toNNReal else 0 := by
      funext ω; simp only [hq.1, hq.2, true_and]
    rw [e]
    exact Measurable.ite hS ((hA _).mono (LBMHigherDim.pathSigmaPlus_mono hqt) le_rfl) measurable_const
  · have e : (fun ω => if 0 ≤ q ∧ (q : ℝ) < t ∧ (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < exitBall R ω
        then A ω (q : ℝ).toNNReal else 0) = fun _ => 0 := by
      funext ω
      have hn : ¬(0 ≤ q ∧ (q : ℝ) < t ∧ (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < exitBall R ω) :=
        fun h => hq ⟨h.1, h.2.1⟩
      simp only [hn, ↓reduceIte]
    rw [e]; exact measurable_const

/-- On a path where `A` is continuous, nondecreasing and starts at `0`, `A^R_t = A_{t∧τ_R}`. -/
theorem stoppedVersion_eq {A : BrownianPath d → ℝ≥0 → ℝ≥0∞} {R : ℝ} {ω : BrownianPath d} (hm : Monotone (A ω))
    (hc : Continuous (A ω)) (h0 : A ω 0 = 0) (t : ℝ≥0) :
    stoppedVersion A R ω t = A ω (stopTimeAt R t ω) := by
  classical
  set s := stopTimeAt R t ω with hs
  have hsfin : min (t : ℝ≥0∞) (exitBall R ω) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
  have hscoe : (s : ℝ≥0∞) = min (t : ℝ≥0∞) (exitBall R ω) := by
    rw [hs, stopTimeAt, ENNReal.coe_toNNReal hsfin]
  unfold stoppedVersion
  refine le_antisymm (iSup_le fun q => ?_) ?_
  · split_ifs with hq
    · refine hm ?_
      have h1 : (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < s := by
        rw [hscoe, lt_min_iff]
        refine ⟨?_, hq.2.2⟩
        rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by exact_mod_cast hq.1)]
        exact hq.2.1
      exact (ENNReal.coe_lt_coe.1 h1).le
    · exact bot_le
  · rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ s from bot_le) with hs0 | hs0
    · rw [← hs0, h0]; exact bot_le
    · have hs0' : (0 : ℝ) < s := hs0
      have hex : ∀ n : ℕ, ∃ q : ℚ, max ((s : ℝ) - 1 / (n + 1)) 0 < q ∧ (q : ℝ) < s := fun n =>
        exists_rat_btwn (max_lt (by have : (0 : ℝ) < 1 / (n + 1) := by positivity
                                    linarith) hs0')
      choose qs hqs using hex
      have hlim : Tendsto (fun n => ((qs n : ℝ))) atTop (𝓝 (s : ℝ)) := by
        have h1 : Tendsto (fun n : ℕ => (s : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (s : ℝ)) := by
          have h2 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          have h3 := (tendsto_const_nhds (x := (s : ℝ))).sub h2
          simpa using h3
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
          (fun n => ((le_max_left _ _).trans (hqs n).1.le)) (fun n => (hqs n).2.le)
      have hlim' : Tendsto (fun n => A ω (qs n : ℝ).toNNReal) atTop (𝓝 (A ω s)) := by
        have h' : Tendsto (fun n => ((qs n : ℝ)).toNNReal) atTop (𝓝 ((s : ℝ).toNNReal)) :=
          (continuous_real_toNNReal.tendsto _).comp hlim
        rw [Real.toNNReal_coe] at h'
        exact (hc.tendsto s).comp h'
      refine le_of_tendsto' hlim' fun n => ?_
      have hq0 : (0 : ℝ) ≤ qs n := (le_max_right _ _).trans (hqs n).1.le
      have hqs' : (qs n : ℝ).toNNReal < s := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq0]; exact (hqs n).2
      have hst : s ≤ t := stopTimeAt_le R t ω
      have hcond : 0 ≤ qs n ∧ ((qs n : ℚ) : ℝ) < t ∧ ((((qs n : ℚ) : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < exitBall R ω := by
        refine ⟨by exact_mod_cast hq0, lt_of_lt_of_le (hqs n).2 (by exact_mod_cast hst), ?_⟩
        have : ((((qs n : ℚ) : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < s := ENNReal.coe_lt_coe.2 hqs'
        rw [hscoe] at this
        exact lt_of_lt_of_le this (min_le_right _ _)
      refine le_iSup_of_le (qs n) ?_
      simp only [hcond.1, hcond.2.1, hcond.2.2, and_self, ↓reduceIte, le_refl]

theorem monotone_stoppedVersion (A : BrownianPath d → ℝ≥0 → ℝ≥0∞) (R : ℝ) (ω : BrownianPath d) :
    Monotone (stoppedVersion A R ω) := by
  classical
  intro t t' htt'
  refine iSup_mono fun q => ?_
  by_cases hq : 0 ≤ q ∧ (q : ℝ) < t ∧ (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < exitBall R ω
  · have hq' : 0 ≤ q ∧ (q : ℝ) < t' ∧ (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < exitBall R ω :=
      ⟨hq.1, lt_of_lt_of_le hq.2.1 (by exact_mod_cast htt'), hq.2.2⟩
    simp only [hq, hq', and_self, ↓reduceIte, le_refl]
  · simp only [hq, ↓reduceIte]; exact bot_le

section Energy

variable {ν : Measure (Euc d)} {A : BrownianPath d → ℝ≥0 → ℝ≥0∞}

/-- On the defining set of a strict PCAF: `A^R = A_{·∧τ_R}`, and the path properties of `A`. -/
theorem stoppedVersion_facts (hA : IsStrictPCAF A) (R : ℝ) (x : Euc d) :
    ∀ᵐ ω ∂(bm x), (∀ t, stoppedVersion A R ω t = A ω (stopTimeAt R t ω)) ∧ Monotone (A ω) ∧
      Continuous (A ω) ∧ A ω 0 = 0 ∧ ∀ t, A ω t ≠ ⊤ := by
  obtain ⟨Λ, -, hΛ, -, hprop⟩ := hA.defining
  filter_upwards [mem_ae_iff.2 (hΛ x)] with ω hω
  obtain ⟨h0, hm, hc, hfin, -⟩ := hprop ω hω
  exact ⟨fun t => stoppedVersion_eq hm hc h0 t, hm, hc, h0, hfin⟩

theorem monotone_stopTimeAt' (R : ℝ) (ω : BrownianPath d) : Monotone fun t => stopTimeAt R t ω := by
  intro a b hab
  simp only
  rw [stopTimeAt_eq_pw, stopTimeAt_eq_pw]
  exact ParameterizedWalk.stopTimeAt_mono _ hab ω

/-- **The stopped strict PCAF satisfies the hypotheses of Lemma L2.8** with potential `g_R[ν](B_t)1{t<τ_R}`
(blueprint L2, Theorem 5.12, uniqueness; R3-d "Stopped strict PCAF, measurable version"). -/
theorem isEnergyPair_stoppedVersion (hd : 2 ≤ d) (hν : IsKatoPB ν) (hA : IsStrictPCAF A)
    (hG : HasGreenMartingale A ν) {R : ℝ} (hR : 0 < R) {x : Euc d} (hx : x ∈ ball (0 : Euc d) R) :
    ∃ M : ℝ≥0, IsEnergyPair (plusFiltration d) (bm x) (stoppedVersion A R) (greenKilled ν R) M := by
  have := hν.1
  obtain ⟨M, hM, -⟩ := exists_greenPot_le hd (greenBallFacts hd) hν hR
  have hfacts := stoppedVersion_facts hA R x
  have hτ := ae_exitBall_ne_top hd (bmOccupation hd) (greenBallFacts hd) hR hx
  have hSVm : ∀ t, Measurable fun ω => stoppedVersion A R ω t := fun t =>
    (measurable_stoppedVersion hA.adapted R t).mono (pathSigmaPlus_le t) le_rfl
  have hTMm : Measurable fun ω => totalMass (stoppedVersion A R ω) := Measurable.iSup fun n => hSVm n
  have hGm : ∀ t, Measurable (greenKilled ν R t) := fun t =>
    (measurable_greenKilled t).mono (LBMHigherDim.pathSigma_le d t) le_rfl
  have hGle : ∀ t ω, greenKilled ν R t ω ≤ M := fun t ω => by
    unfold greenKilled; split_ifs
    · exact hM _
    · exact bot_le
  have hTM : ∀ᵐ ω ∂(bm x), totalMass (stoppedVersion A R ω) = A ω (exitBall R ω).toNNReal := by
    filter_upwards [hfacts, hτ] with ω hω hτω
    refine le_antisymm (iSup_le fun n => ?_) ?_
    · rw [hω.1]
      exact hω.2.1 (ENNReal.toNNReal_mono hτω (min_le_right _ _))
    · obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hτω
      refine le_iSup_of_le n ?_
      rw [hω.1, stopTimeAt_of_le (by exact_mod_cast hn.le)]
  refine ⟨M, ⟨fun t => measurable_stoppedVersion hA.adapted R t, ?_, fun t => ?_, fun t ω => hGle t ω,
    fun t Z hZ => ?_⟩⟩
  · filter_upwards [hfacts, hTM] with ω hω hTMω
    refine ⟨?_, monotone_stoppedVersion A R ω, ?_, ?_⟩
    · rw [hω.1, le_antisymm (stopTimeAt_le R 0 ω) bot_le, hω.2.2.2.1]
    · rw [show stoppedVersion A R ω = fun t => A ω (stopTimeAt R t ω) from funext hω.1]
      refine hω.2.2.1.comp ?_
      simp_rw [stopTimeAt_eq_pw]
      exact ParameterizedWalk.continuous_stopTimeAt _ ω
    · rw [hTMω]; exact hω.2.2.2.2 _
  · exact (measurable_greenKilled t).mono (pathSigma_le_pathSigmaPlus t) le_rfl
  · -- the Markov identity
    obtain ⟨hG1, hG2⟩ := hG R hR x hx
    set X : BrownianPath d → ℝ≥0∞ := fun ω => totalMass (stoppedVersion A R ω) - stoppedVersion A R ω t with hX
    have hXm : Measurable X := hTMm.sub (hSVm t)
    have hfinA : ∀ u : ℝ≥0, ∫⁻ ω, stoppedVersion A R ω u ∂(bm x) ≠ ⊤ := fun u => by
      refine ne_top_of_le_ne_top (hG1 u).2.lintegral_lt_top.ne (le_of_eq (lintegral_congr_ae ?_))
      filter_upwards [hfacts, (hG1 u).1] with ω hω hne
      rw [hω.1, ENNReal.ofReal_toReal hne]
    have hK : ∀ E, MeasurableSet[pathSigmaPlus d t] E →
        ∫⁻ ω in E, X ω ∂(bm x) = ∫⁻ ω in E, greenKilled ν R t ω ∂(bm x) := by
      intro E hE
      have hEm : MeasurableSet E := pathSigmaPlus_le t E hE
      have hfinE : ∀ u : ℝ≥0, ∫⁻ ω in E, stoppedVersion A R ω u ∂(bm x) ≠ ⊤ := fun u =>
        ne_top_of_le_ne_top (hfinA u) (setLIntegral_le_lintegral _ _)
      have hGfin : ∀ u : ℝ≥0, ∫⁻ ω in E, greenKilled ν R u ω ∂(bm x) ≠ ⊤ := fun u => by
        refine ne_top_of_le_ne_top (b := (M : ℝ≥0∞)) ENNReal.coe_ne_top ?_
        calc ∫⁻ ω in E, greenKilled ν R u ω ∂(bm x) ≤ ∫⁻ _ in E, (M : ℝ≥0∞) ∂(bm x) := lintegral_mono (hGle u)
          _ ≤ M := by
            rw [setLIntegral_const]
            exact mul_le_of_le_one_right bot_le prob_le_one
      have hI : ∀ u : ℝ≥0, ∫ ω in E, ((greenKilled ν R u ω).toReal + (A ω (stopTimeAt R u ω)).toReal) ∂(bm x) =
          (∫⁻ ω in E, greenKilled ν R u ω ∂(bm x)).toReal + (∫⁻ ω in E, stoppedVersion A R ω u ∂(bm x)).toReal := by
        intro u
        have hGi : Integrable (fun ω => (greenKilled ν R u ω).toReal) (bm x) :=
          Integrable.of_bound (hGm u).ennreal_toReal.aestronglyMeasurable (M : ℝ) (Eventually.of_forall fun ω => by
            rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
            exact ENNReal.toReal_le_coe_of_le_coe (hGle u ω))
        rw [integral_add hGi.integrableOn (hG1 u).2.integrableOn,
          integral_toReal (hGm u).aemeasurable.restrict (ae_restrict_of_ae (Eventually.of_forall fun ω =>
            lt_of_le_of_lt (hGle u ω) ENNReal.coe_lt_top))]
        congr 1
        have e : ∫ ω in E, (A ω (stopTimeAt R u ω)).toReal ∂(bm x) = ∫ ω in E, (stoppedVersion A R ω u).toReal ∂(bm x) :=
          integral_congr_ae (ae_restrict_of_ae (by filter_upwards [hfacts] with ω hω; rw [hω.1]))
        rw [e, integral_toReal (hSVm u).aemeasurable.restrict (ae_restrict_of_ae (by
          filter_upwards [hfacts] with ω hω; rw [hω.1]; exact lt_top_iff_ne_top.2 (hω.2.2.2.2 _)))]
      have hkey : ∀ s : ℝ≥0, t ≤ s → ∫⁻ ω in E, greenKilled ν R s ω ∂(bm x) + ∫⁻ ω in E, stoppedVersion A R ω s ∂(bm x) =
          ∫⁻ ω in E, greenKilled ν R t ω ∂(bm x) + ∫⁻ ω in E, stoppedVersion A R ω t ∂(bm x) := by
        intro s hts
        have h := hG2 t s hts E hE
        simp_rw [greenPot_stopTimeAt] at h
        rw [hI, hI, ← ENNReal.toReal_add (hGfin s) (hfinE s), ← ENNReal.toReal_add (hGfin t) (hfinE t)] at h
        exact (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.2 ⟨hGfin s, hfinE s⟩)
          (ENNReal.add_ne_top.2 ⟨hGfin t, hfinE t⟩)).1 h
      have T1 : Tendsto (fun n : ℕ => ∫⁻ ω in E, greenKilled ν R n ω ∂(bm x)) atTop (𝓝 0) := by
        have := tendsto_lintegral_of_dominated_convergence (μ := (bm x).restrict E) (fun _ => (M : ℝ≥0∞))
          (F := fun n : ℕ => greenKilled ν R n) (f := fun _ => 0) (fun n => hGm n)
          (fun n => Eventually.of_forall (hGle n)) (by
            rw [lintegral_const]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)) (by
            refine ae_restrict_of_ae ?_
            filter_upwards [hτ] with ω hτω
            obtain ⟨n₀, hn₀⟩ := ENNReal.exists_nat_gt hτω
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [eventually_ge_atTop n₀] with n hn
            unfold greenKilled
            have hnl : ¬ (((n : ℕ) : ℝ≥0) : ℝ≥0∞) < exitBall R ω := not_lt.2 (hn₀.le.trans (by exact_mod_cast hn))
            simp only [hnl, ↓reduceIte])
        simpa using this
      have T2 : Tendsto (fun n : ℕ => ∫⁻ ω in E, stoppedVersion A R ω n ∂(bm x)) atTop
          (𝓝 (∫⁻ ω in E, totalMass (stoppedVersion A R ω) ∂(bm x))) := by
        have hmono : Monotone fun n : ℕ => fun ω => stoppedVersion A R ω n := fun n m hnm ω =>
          monotone_stoppedVersion A R ω (by exact_mod_cast hnm)
        have e : ∫⁻ ω in E, totalMass (stoppedVersion A R ω) ∂(bm x) =
            ⨆ n : ℕ, ∫⁻ ω in E, stoppedVersion A R ω n ∂(bm x) := lintegral_iSup (fun n => hSVm n) hmono
        rw [e]
        exact tendsto_atTop_iSup fun n m hnm => lintegral_mono fun ω => hmono hnm ω
      have hlim : ∫⁻ ω in E, totalMass (stoppedVersion A R ω) ∂(bm x) =
          ∫⁻ ω in E, greenKilled ν R t ω ∂(bm x) + ∫⁻ ω in E, stoppedVersion A R ω t ∂(bm x) := by
        have h1 := T1.add T2
        rw [zero_add] at h1
        refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
        obtain ⟨n₀, hn₀⟩ := exists_nat_ge (t : ℝ)
        filter_upwards [eventually_ge_atTop n₀] with n hn
        exact (hkey n (by
          have : (t : ℝ) ≤ n := hn₀.trans (by exact_mod_cast hn)
          exact_mod_cast this)).symm
      rw [hX, lintegral_sub' (hSVm t).aemeasurable (hfinE t)
        (Eventually.of_forall fun ω => le_totalMass (monotone_stoppedVersion A R ω) t), hlim,
        ENNReal.add_sub_cancel_right (hfinE t)]
    -- from events to `𝓕⁺_t`-measurable weights
    refine @Measurable.ennreal_induction _ (pathSigmaPlus d t)
      (fun Z => ∫⁻ ω, Z ω * X ω ∂(bm x) = ∫⁻ ω, Z ω * greenKilled ν R t ω ∂(bm x)) ?_ ?_ ?_ Z hZ
    · intro c s hs
      have hsm : MeasurableSet s := pathSigmaPlus_le t s hs
      have e : ∀ F : BrownianPath d → ℝ≥0∞,
          (fun ω => s.indicator (fun _ => c) ω * F ω) = s.indicator (fun ω => c * F ω) := fun F => by
        funext ω; by_cases h : ω ∈ s <;> simp [h]
      rw [e, e, lintegral_indicator hsm, lintegral_indicator hsm, lintegral_const_mul c hXm,
        lintegral_const_mul c (hGm t), hK s hs]
    · intro f g _ hf hg hPf hPg
      have hf' : Measurable f := hf.mono (pathSigmaPlus_le t) le_rfl
      have hg' : Measurable g := hg.mono (pathSigmaPlus_le t) le_rfl
      simp only [Pi.add_apply, add_mul] at hPf hPg ⊢
      have h1 : Measurable fun ω => f ω * X ω := hf'.mul hXm
      have h2 : Measurable fun ω => f ω * greenKilled ν R t ω := hf'.mul (hGm t)
      rw [lintegral_add_left h1, lintegral_add_left h2, hPf, hPg]
    · intro f hf hmono hP
      have hf' : ∀ n, Measurable (f n) := fun n => (hf n).mono (pathSigmaPlus_le t) le_rfl
      simp only [ENNReal.iSup_mul]
      have h1 : ∀ n, Measurable fun ω => f n ω * X ω := fun n => (hf' n).mul hXm
      have h2 : ∀ n, Measurable fun ω => f n ω * greenKilled ν R t ω := fun n => (hf' n).mul (hGm t)
      rw [lintegral_iSup h1 (fun n m h ω => mul_le_mul' (hmono h ω) le_rfl),
        lintegral_iSup h2 (fun n m h ω => mul_le_mul' (hmono h ω) le_rfl)]
      exact iSup_congr hP

end Energy

/-- **Theorem 5.12, uniqueness among strict PCAFs** (blueprint L2): for `ν ∈ 𝒦_pb`, a PCAF in the strict sense satisfying
(5.6) equals `F^ν` `P_x`-a.s., for every start `x` (the uniqueness clause of target (a1)). -/
theorem ae_eq_pcafClock_of_isStrictPCAF (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsKatoPB ν)
    {A : BrownianPath d → ℝ≥0 → ℝ≥0∞} (hA : IsStrictPCAF A) (hG : HasGreenMartingale A ν) (x : Euc d) :
    ∀ᵐ ω ∂(bm x), ∀ t, A ω t = pcafClock ν ω t := by
  have := hν.1
  set Rn : ℕ → ℝ := fun n => ‖x‖ + 1 + n with hRn
  have hRpos : ∀ n, 0 < Rn n := fun n => by simp only [hRn]; positivity
  have hxR : ∀ n, x ∈ ball (0 : Euc d) (Rn n) := fun n => by
    rw [mem_ball, dist_zero_right]; simp only [hRn]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hstep : ∀ n : ℕ, ∀ᵐ ω ∂(bm x), ∀ t, A ω (stopTimeAt (Rn n) t ω) = pcafClock ν ω (stopTimeAt (Rn n) t ω) := by
    intro n
    obtain ⟨M, hM⟩ := isEnergyPair_stoppedVersion hd hν hA hG (hRpos n) (hxR n)
    have h1 := ae_eq_killedF_of_isEnergyPair hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hν
      (hRpos n) (hxR n) hM
    filter_upwards [h1, stoppedVersion_facts hA (Rn n) x] with ω h1 h2 t
    rw [← h2.1 t, h1 t]; rfl
  rw [← ae_all_iff] at hstep
  filter_upwards [hstep] with ω hω t
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn ω.continuous.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_ge C
  have hτ : (t : ℝ≥0∞) ≤ exitBall (Rn n) ω := le_exitBall_of_forall fun s hs => by
    have hs' : s ∈ Icc (0 : ℝ≥0) t := ⟨bot_le, (ENNReal.coe_lt_coe.1 hs).le⟩
    rw [mem_ball, dist_zero_right]; simp only [hRn]; linarith [hC s hs', norm_nonneg x]
  have h := hω n t
  rwa [stopTimeAt_of_ge hτ] at h

end LBMHigherDim.PCAF

namespace LBMHigherDim

/-- **Theorem 5.12, uniqueness among strict PCAFs** (blueprint L2; target (a1), uniqueness clause, deterministic in
`ν ∈ 𝒦_pb`). -/
theorem kato_strictUniqueness {d : ℕ} (hd : 2 ≤ d) {ν : Measure (BouRabeeGwynne.Euc d)} (hν : IsKatoPB ν)
    {A : BouRabeeGwynne.BrownianPath d → ℝ≥0 → ℝ≥0∞} (hA : IsStrictPCAF A) (hG : HasGreenMartingale A ν)
    (x : BouRabeeGwynne.Euc d) : ∀ᵐ ω ∂(bm x), ∀ t, A ω t = pcafClock ν ω t :=
  PCAF.ae_eq_pcafClock_of_isStrictPCAF hd hν hA hG x

end LBMHigherDim
