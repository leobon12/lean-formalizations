import LBMHigherDim.Spectral.Diverge

/-!
# Proposition L3.7: bridge clocks (blueprint L3, Proposition L3.7; Theorem 5.15 for an admissible measure)

* (D0) `ae_bridge_of_ae_bm`: an `𝓕⁰_r`-event of full `P_x`-measure has full `P_{x,y,t}`-measure (`r < t`; (Br1)).
* `CauchyRatOn.tendstoUniformlyOn`: on LBM-PCAF's `cauchyRatOn ν T` (uniform Cauchy property of the dyadic approximations at
  the rational times of `[0,T]`, an `𝓕⁰_T`-event) the approximations converge uniformly on `[0,T]` to the clock, which is
  finite and continuous there.
* (D2), (D4) `ae_bridge_clock`: for admissible `ν`, `P_{x,y,t}`-a.s. the clock is finite, continuous and strictly increasing
  on `[0,t]`, and `F_s(ω) + F_{t−s}(ω̂^t) = F_{t/2}(ω) + F_{t/2}(ω̂^t)` for `s ∈ [t/2, t]`.
* (D5) `ae_bridge_pcafClock_scale`: `P_{x,y,c²t}`-a.s. `F^ν_{c²s}(ω) = F^{ν^{[c]}}_s(ω^{(c)})` for `s ∈ [0,t]`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- **(D0)** (blueprint L3, Proposition L3.7): for `r < t`, an `𝓕⁰_r`-measurable event of full `P_x`-measure has full
`P_{x,y,t}`-measure, by the absolute continuity (Br1). -/
theorem ae_bridge_of_ae_bm (x y : Euc d) {r t : ℝ≥0} (hrt : r < t) {E : Set (BrownianPath d)}
    (hE : MeasurableSet[pathSigma d r] E) (h : ∀ᵐ ω ∂(bm x), ω ∈ E) : ∀ᵐ ω ∂(bridge x y t), ω ∈ E := by
  rw [ae_iff] at h ⊢
  have hEc : MeasurableSet[pathSigma d r] Eᶜ := hE.compl
  rw [show {a | a ∉ E} = Eᶜ from rfl] at h ⊢
  rw [bridge_eq_withDensity' x y hrt hEc]
  exact setLIntegral_measure_zero _ _ h

/-- On `cauchyRatOn ν T`, the bound of the Cauchy property extends from the rational times to all times of `[0,T]`. -/
theorem CauchyRatOn.abs_sub_le {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {T : ℝ≥0} {ω : BrownianPath d}
    {m K : ℕ} (hK : ∀ j k : ℕ, K ≤ j → K ≤ k → ∀ q : ℚ, 0 ≤ q → (q : ℝ) ≤ T →
      |GMCTilings.clockApprox ν ((1 / 2) ^ j) ω (q : ℝ).toNNReal -
        GMCTilings.clockApprox ν ((1 / 2) ^ k) ω (q : ℝ).toNNReal| ≤ 1 / ((m : ℝ) + 1))
    {j k : ℕ} (hj : K ≤ j) (hk : K ≤ k) {s : ℝ≥0} (hs : s ≤ T) :
    |GMCTilings.clockApprox ν ((1 / 2) ^ j) ω s - GMCTilings.clockApprox ν ((1 / 2) ^ k) ω s| ≤ 1 / ((m : ℝ) + 1) := by
  obtain ⟨q, hq, hqlim⟩ := PCAF.exists_seq_rat_le_tendsto s
  have hl : Tendsto (fun i => |GMCTilings.clockApprox ν ((1 / 2) ^ j) ω ((q i : ℝ)).toNNReal -
      GMCTilings.clockApprox ν ((1 / 2) ^ k) ω ((q i : ℝ)).toNNReal|) atTop
      (𝓝 |GMCTilings.clockApprox ν ((1 / 2) ^ j) ω s - GMCTilings.clockApprox ν ((1 / 2) ^ k) ω s|) :=
    ((((GMCTilings.continuous_clockApprox ν (GMCTilings.dyadic_pos j) ω).tendsto s).comp hqlim).sub
      (((GMCTilings.continuous_clockApprox ν (GMCTilings.dyadic_pos k) ω).tendsto s).comp hqlim)).abs
  exact le_of_tendsto' hl fun i => hK j k hj hk (q i) (hq i).1 ((hq i).2.trans (by exact_mod_cast hs))

/-- On `cauchyRatOn ν T`, the dyadic approximations converge uniformly on `[0,T]` to `F^ν` (as reals). -/
theorem CauchyRatOn.tendstoUniformlyOn {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {T : ℝ≥0}
    {ω : BrownianPath d} (hω : PCAF.cauchyRatOn ν T ω) :
    TendstoUniformlyOn (fun (k : ℕ) (s : ℝ≥0) => GMCTilings.clockApprox ν ((1 / 2) ^ k) ω s)
      (fun s => (pcafClock ν ω s).toReal) atTop (Icc 0 T) := by
  have hlim : ∀ s ≤ T, Tendsto (fun k : ℕ => GMCTilings.clockApprox ν ((1 / 2) ^ k) ω s) atTop
      (𝓝 (pcafClock ν ω s).toReal) := by
    intro s hs
    have h1 := (ENNReal.tendsto_toReal (PCAF.cauchyRatOn.pcafClock_ne_top hω hs)).comp (hω.tendsto hs)
    refine h1.congr fun k => ?_
    simp only [Function.comp_apply]
    exact ENNReal.toReal_ofReal (GMCTilings.clockApprox_nonneg ν (GMCTilings.dyadic_pos k) _ _)
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hη
  obtain ⟨K, hK⟩ := hω m
  filter_upwards [eventually_ge_atTop K] with k hk s hs
  rw [dist_comm, Real.dist_eq]
  have hle : |GMCTilings.clockApprox ν ((1 / 2) ^ k) ω s - (pcafClock ν ω s).toReal| ≤ 1 / ((m : ℝ) + 1) :=
    le_of_tendsto ((tendsto_const_nhds.sub (hlim s hs.2)).abs)
      ((eventually_ge_atTop K).mono fun j hj => CauchyRatOn.abs_sub_le hK hk hj hs.2)
  linarith

/-- On `cauchyRatOn ν T`, the clock is finite and continuous on `[0,T]`. -/
theorem CauchyRatOn.continuousOn {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {T : ℝ≥0} {ω : BrownianPath d}
    (hω : PCAF.cauchyRatOn ν T ω) : ContinuousOn (pcafClock ν ω) (Icc 0 T) := by
  have hc : ContinuousOn (fun s => (pcafClock ν ω s).toReal) (Icc 0 T) :=
    (CauchyRatOn.tendstoUniformlyOn hω).continuousOn (Eventually.of_forall fun k =>
      (GMCTilings.continuous_clockApprox ν (GMCTilings.dyadic_pos k) ω).continuousOn).frequently
  refine (ENNReal.continuous_ofReal.comp_continuousOn hc).congr fun s hs => ?_
  simp only [Function.comp_apply]
  exact (ENNReal.ofReal_toReal (PCAF.cauchyRatOn.pcafClock_ne_top hω hs.2)).symm

/-- Monotone and strictly increasing at the rational times of `[0,r]` ⟹ strictly increasing on `[0,r]`. -/
theorem strictMonoOn_of_rat {f : ℝ≥0 → ℝ≥0∞} (hmono : Monotone f) {r : ℝ≥0}
    (h : ∀ q q' : ℚ, 0 ≤ q → q < q' → (q' : ℝ) ≤ r → f (q : ℝ).toNNReal < f (q' : ℝ).toNNReal) :
    StrictMonoOn f (Icc 0 r) := by
  intro s hs s' hs' hss'
  have hss'R : (s : ℝ) < s' := by exact_mod_cast hss'
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hss'R
  obtain ⟨q', hq'1, hq'2⟩ := exists_rat_btwn hq2
  have hq0 : (0 : ℝ) ≤ q := (NNReal.coe_nonneg s).trans hq1.le
  have hq0' : (0 : ℚ) ≤ q := by exact_mod_cast hq0
  have hqq' : q < q' := by exact_mod_cast hq'1
  have hq'r : (q' : ℝ) ≤ r := hq'2.le.trans (by exact_mod_cast hs'.2)
  calc f s ≤ f (q : ℝ).toNNReal := hmono (Real.le_toNNReal_iff_coe_le hq0 |>.2 hq1.le)
    _ < f (q' : ℝ).toNNReal := h q q' hq0' hqq' hq'r
    _ ≤ f s' := hmono (Real.toNNReal_le_iff_le_coe.2 hq'2.le)

/-- The good event on `[0,r]`: uniform Cauchy property of the dyadic approximations at rational times and strict increase
of the clock at rational times (an `𝓕⁰_r`-event). -/
def bridgeHalfGood (ν : Measure (Euc d)) (r : ℝ≥0) : Set (BrownianPath d) :=
  {ω | PCAF.cauchyRatOn ν r ω ∧ ∀ q q' : ℚ, 0 ≤ q → q < q' → (q' : ℝ) ≤ r →
    pcafClock ν ω (q : ℝ).toNNReal < pcafClock ν ω (q' : ℝ).toNNReal}

theorem measurableSet_bridgeHalfGood (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] (r : ℝ≥0) :
    MeasurableSet[pathSigma d r] (bridgeHalfGood ν r) := by
  have h1 : MeasurableSet[pathSigma d r] {ω : BrownianPath d | PCAF.cauchyRatOn ν r ω} := by
    have h := PCAF.measurable_stopPath_pathSigma (d := d) r (PCAF.measurableSet_cauchyRatOn (ν := ν) r)
    have e : PCAF.stopPath r ⁻¹' {ω : BrownianPath d | PCAF.cauchyRatOn ν r ω} =
        {ω : BrownianPath d | PCAF.cauchyRatOn ν r ω} := by
      ext ω; exact PCAF.cauchyRatOn_stopPath ν r ω
    rwa [e] at h
  have h2 : MeasurableSet[pathSigma d r] {ω : BrownianPath d | ∀ q q' : ℚ, 0 ≤ q → q < q' → (q' : ℝ) ≤ r →
      pcafClock ν ω (q : ℝ).toNNReal < pcafClock ν ω (q' : ℝ).toNNReal} := by
    have e : {ω : BrownianPath d | ∀ q q' : ℚ, 0 ≤ q → q < q' → (q' : ℝ) ≤ r →
        pcafClock ν ω (q : ℝ).toNNReal < pcafClock ν ω (q' : ℝ).toNNReal} =
        ⋂ q : ℚ, ⋂ q' : ℚ, {ω | 0 ≤ q → q < q' → (q' : ℝ) ≤ r →
          pcafClock ν ω (q : ℝ).toNNReal < pcafClock ν ω (q' : ℝ).toNNReal} := by
      ext ω; simp only [mem_ofPred_eq, mem_iInter]
    rw [e]
    refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun q' => ?_
    by_cases hc : 0 ≤ q ∧ q < q' ∧ (q' : ℝ) ≤ r
    · have hqq : ((q : ℝ)).toNNReal ≤ r := Real.toNNReal_le_iff_le_coe.2
        ((show (q : ℝ) ≤ q' by exact_mod_cast hc.2.1.le).trans hc.2.2)
      have hq'r : ((q' : ℝ)).toNNReal ≤ r := Real.toNNReal_le_iff_le_coe.2 hc.2.2
      have m1 := (PCAF.measurable_pcafClock_pathSigma (ν := ν) ((q : ℝ).toNNReal)).mono
        (PCAF.pathSigma_mono hqq) le_rfl
      have m2 := (PCAF.measurable_pcafClock_pathSigma (ν := ν) ((q' : ℝ).toNNReal)).mono
        (PCAF.pathSigma_mono hq'r) le_rfl
      have e2 : {ω : BrownianPath d | 0 ≤ q → q < q' → (q' : ℝ) ≤ r →
          pcafClock ν ω (q : ℝ).toNNReal < pcafClock ν ω (q' : ℝ).toNNReal} =
          {ω | pcafClock ν ω (q : ℝ).toNNReal < pcafClock ν ω (q' : ℝ).toNNReal} := by
        ext ω; simp only [mem_ofPred_eq]; exact ⟨fun h => h hc.1 hc.2.1 hc.2.2, fun h _ _ _ => h⟩
      rw [e2]
      exact measurableSet_lt m1 m2
    · have e2 : {ω : BrownianPath d | 0 ≤ q → q < q' → (q' : ℝ) ≤ r →
          pcafClock ν ω (q : ℝ).toNNReal < pcafClock ν ω (q' : ℝ).toNNReal} = univ := by
        ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true]; intro h1 h2 h3; exact absurd ⟨h1, h2, h3⟩ hc
      rw [e2]; exact MeasurableSet.univ
  exact h1.inter h2

theorem ae_mem_bridgeHalfGood (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsAdmissible ν) (x : Euc d) (r : ℝ≥0) :
    ∀ᵐ ω ∂(bm x), ω ∈ bridgeHalfGood ν r := by
  have := hν.1.1
  filter_upwards [PCAF.ae_clockExists hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hν.1 x, hν.2 x]
    with ω h1 h2
  exact ⟨PCAF.ClockExists.cauchyRatOn h1 r, fun q q' _ hqq' _ => h2 (Real.toNNReal_lt_toNNReal_iff_of_nonneg
    (by exact_mod_cast ‹0 ≤ q›) |>.2 (by exact_mod_cast hqq'))⟩

theorem revPath_eq_pcaf (T : ℝ≥0) (ω : BrownianPath d) : revPath T ω = PCAF.revPath T ω := rfl

/-- The limit of the dyadic approximations at `s ≤ r` on `bridgeHalfGood ν r`, as a real number. -/
theorem BridgeHalfGood.tendsto_toReal {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {r : ℝ≥0} {ω : BrownianPath d}
    (hω : ω ∈ bridgeHalfGood ν r) {s : ℝ≥0} (hs : s ≤ r) :
    Tendsto (fun k : ℕ => GMCTilings.clockApprox ν ((1 / 2) ^ k) ω s) atTop (𝓝 (pcafClock ν ω s).toReal) := by
  have h1 := (ENNReal.tendsto_toReal (PCAF.cauchyRatOn.pcafClock_ne_top hω.1 hs)).comp (hω.1.tendsto hs)
  refine h1.congr fun k => ?_
  simp only [Function.comp_apply]
  exact ENNReal.toReal_ofReal (GMCTilings.clockApprox_nonneg ν (GMCTilings.dyadic_pos k) _ _)

/-- **Proposition L3.7 (D2), (D4)** (blueprint L3): for admissible `ν` and `t > 0`, `P_{x,y,t}`-a.s. the clock is finite,
continuous and strictly increasing on `[0,t]`, and `F_s(ω) + F_{t−s}(ω̂^t) = F_{t/2}(ω) + F_{t/2}(ω̂^t)` for
`s ∈ [t/2, t]` (in particular `F_t(ω) = F_{t/2}(ω) + F_{t/2}(ω̂^t)`). -/
theorem ae_bridge_clock (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsAdmissible ν) (x y : Euc d) {t : ℝ≥0}
    (ht : 0 < t) :
    ∀ᵐ ω ∂(bridge x y t), (∀ s ≤ t, pcafClock ν ω s ≠ ⊤) ∧ ContinuousOn (pcafClock ν ω) (Icc 0 t) ∧
      StrictMonoOn (pcafClock ν ω) (Icc 0 t) ∧
      ∀ s : ℝ≥0, t / 2 ≤ s → s ≤ t →
        pcafClock ν ω s + pcafClock ν (revPath t ω) (t - s) = pcafClock ν ω (t / 2) + pcafClock ν (revPath t ω) (t / 2) := by
  have := hν.1.1
  set r : ℝ≥0 := t / 2 with hr
  have hrt : r < t := NNReal.half_lt_self ht.ne'
  have htr : t - r = r := by
    rw [hr]; ext; rw [NNReal.coe_sub (NNReal.half_le_self t)]; push_cast; ring
  have h1 : ∀ᵐ ω ∂(bridge x y t), ω ∈ bridgeHalfGood ν r :=
    ae_bridge_of_ae_bm x y hrt (measurableSet_bridgeHalfGood ν r) (ae_mem_bridgeHalfGood hd hν x r)
  have h2 : ∀ᵐ ω ∂(bridge x y t), revPath t ω ∈ bridgeHalfGood ν r := by
    have h := ae_bridge_of_ae_bm y x hrt (measurableSet_bridgeHalfGood ν r) (ae_mem_bridgeHalfGood hd hν y r)
    rw [← bridge_map_revPath x y ht] at h
    exact ae_of_ae_map (measurable_revPath t).aemeasurable h
  filter_upwards [h1, h2] with ω hω hω'
  set F := pcafClock ν ω with hF
  set G := pcafClock ν (revPath t ω) with hG
  have hmono : Monotone F := PCAF.monotone_pcafClock ω
  have hmonoG : Monotone G := PCAF.monotone_pcafClock _
  -- the second half: `F_s = F_r + G_r − G_{t−s}`
  have hsec : ∀ s : ℝ≥0, r ≤ s → s ≤ t → F s ≠ ⊤ ∧ (F s).toReal = (F r).toReal + (G r).toReal - (G (t - s)).toReal := by
    intro s hrs hst
    have hts : t - s ≤ r := by rw [← htr]; exact tsub_le_tsub_left hrs t
    have hid : ∀ k : ℕ, GMCTilings.clockApprox ν ((1 / 2) ^ k) ω s =
        GMCTilings.clockApprox ν ((1 / 2) ^ k) ω r + GMCTilings.clockApprox ν ((1 / 2) ^ k) (revPath t ω) r -
          GMCTilings.clockApprox ν ((1 / 2) ^ k) (revPath t ω) (t - s) := by
      intro k
      have e1 := PCAF.clockApprox_revPath (ν := ν) (GMCTilings.dyadic_pos k) ω (tsub_le_self : t - s ≤ t)
      have e2 := PCAF.clockApprox_revPath (ν := ν) (GMCTilings.dyadic_pos k) ω hrt.le
      rw [tsub_tsub_cancel_of_le hst] at e1
      rw [htr] at e2
      rw [← revPath_eq_pcaf] at e1 e2
      linarith
    have hlim : Tendsto (fun k : ℕ => GMCTilings.clockApprox ν ((1 / 2) ^ k) ω s) atTop
        (𝓝 ((F r).toReal + (G r).toReal - (G (t - s)).toReal)) := by
      refine (((BridgeHalfGood.tendsto_toReal hω le_rfl).add (BridgeHalfGood.tendsto_toReal hω' le_rfl)).sub
        (BridgeHalfGood.tendsto_toReal hω' hts)).congr fun k => (hid k).symm
    have hL0 : 0 ≤ (F r).toReal + (G r).toReal - (G (t - s)).toReal :=
      ge_of_tendsto' hlim fun k => GMCTilings.clockApprox_nonneg ν (GMCTilings.dyadic_pos k) _ _
    have hFs : F s = ENNReal.ofReal ((F r).toReal + (G r).toReal - (G (t - s)).toReal) := by
      have := ENNReal.tendsto_ofReal hlim
      rw [hF]; unfold pcafClock; exact this.limsup_eq
    exact ⟨by rw [hFs]; exact ENNReal.ofReal_ne_top, by rw [hFs, ENNReal.toReal_ofReal hL0]⟩
  have hfin : ∀ s ≤ t, F s ≠ ⊤ := by
    intro s hst
    rcases le_total s r with hsr | hrs
    · exact PCAF.cauchyRatOn.pcafClock_ne_top hω.1 hsr
    · exact (hsec s hrs hst).1
  have hGfin : ∀ s ≤ r, G s ≠ ⊤ := fun s hs => PCAF.cauchyRatOn.pcafClock_ne_top hω'.1 hs
  refine ⟨hfin, ?_, ?_, ?_⟩
  · -- continuity
    have hIcc : Icc (0 : ℝ≥0) t = Icc 0 r ∪ Icc r t := (Icc_union_Icc_eq_Icc (zero_le) hrt.le).symm
    rw [hIcc]
    refine (CauchyRatOn.continuousOn hω.1).union_of_isClosed ?_ isClosed_Icc isClosed_Icc
    have hGc : ContinuousOn (fun s : ℝ≥0 => (G (t - s)).toReal) (Icc r t) := by
      have hc := CauchyRatOn.continuousOn hω'.1
      have hmaps : MapsTo (fun s : ℝ≥0 => t - s) (Icc r t) (Icc 0 r) := fun s hs =>
        ⟨zero_le, by rw [← htr]; exact tsub_le_tsub_left hs.1 t⟩
      refine ContinuousOn.comp (g := fun u => (G u).toReal) ?_ (continuous_const.sub continuous_id).continuousOn hmaps
      exact ContinuousOn.comp (g := ENNReal.toReal) (ENNReal.continuousOn_toReal.mono fun u hu => hu) hc
        (fun u hu => hGfin u hu.2)
    have hFc : ContinuousOn (fun s => ENNReal.ofReal ((F r).toReal + (G r).toReal - (G (t - s)).toReal)) (Icc r t) :=
      ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_const.sub hGc)
    refine hFc.congr fun s hs => ?_
    show F s = ENNReal.ofReal ((F r).toReal + (G r).toReal - (G (t - s)).toReal)
    rw [← (hsec s hs.1 hs.2).2, ENNReal.ofReal_toReal (hsec s hs.1 hs.2).1]
  · -- strict increase
    have h1st : StrictMonoOn F (Icc 0 r) := strictMonoOn_of_rat hmono hω.2
    have hGst : StrictMonoOn G (Icc 0 r) := strictMonoOn_of_rat hmonoG hω'.2
    have h2nd : StrictMonoOn F (Icc r t) := by
      intro s hs s' hs' hss'
      have hts : t - s ≤ r := by rw [← htr]; exact tsub_le_tsub_left hs.1 t
      have hts' : t - s' ≤ r := by rw [← htr]; exact tsub_le_tsub_left hs'.1 t
      have hlt : G (t - s') < G (t - s) := hGst ⟨zero_le, hts'⟩ ⟨zero_le, hts⟩
        (tsub_lt_tsub_left_of_le hs'.2 hss')
      have hltR : (G (t - s')).toReal < (G (t - s)).toReal :=
        (ENNReal.toReal_lt_toReal (hGfin _ hts') (hGfin _ hts)).2 hlt
      have e := (hsec s hs.1 hs.2).2
      have e' := (hsec s' hs'.1 hs'.2).2
      have : (F s).toReal < (F s').toReal := by linarith
      exact (ENNReal.toReal_lt_toReal (hsec s hs.1 hs.2).1 (hsec s' hs'.1 hs'.2).1).1 this
    intro s hs s' hs' hss'
    rcases le_total s' r with h1 | h1
    · exact h1st ⟨zero_le, hss'.le.trans h1⟩ ⟨zero_le, h1⟩ hss'
    · rcases le_total r s with h2 | h2
      · exact h2nd ⟨h2, hs.2⟩ ⟨h1, hs'.2⟩ hss'
      · rcases eq_or_lt_of_le h2 with h3 | h3
        · rw [h3]; exact h2nd ⟨le_rfl, hrt.le⟩ ⟨h1, hs'.2⟩ (h3 ▸ hss')
        · exact (h1st ⟨zero_le, h2⟩ ⟨zero_le, le_rfl⟩ h3).trans_le (hmono h1)
  · -- (D4)
    intro s hrs hst
    have hts : t - s ≤ r := by rw [← htr]; exact tsub_le_tsub_left hrs t
    have e := (hsec s hrs hst).2
    rw [← ENNReal.ofReal_toReal (hfin s hst), ← ENNReal.ofReal_toReal (hGfin _ hts),
      ← ENNReal.ofReal_toReal (hfin r hrt.le), ← ENNReal.ofReal_toReal (hGfin r le_rfl),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, e]
    congr 1
    ring

/-! ### (D5): scaling under the bridge -/

/-- The clock at time `t` depends only on the path on `[0,t]`. -/
theorem pcafClock_congr (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] {ω ω' : BrownianPath d} {t : ℝ≥0}
    (h : ∀ u ≤ t, ω u = ω' u) : pcafClock ν ω t = pcafClock ν ω' t := by
  unfold pcafClock
  congr 1
  funext k
  congr 1
  exact GMCTilings.clockApprox_congr ν (GMCTilings.dyadic_pos k) ω h

theorem mem_bridgeHalfGood_congr (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] {ω ω' : BrownianPath d} {r : ℝ≥0}
    (h : ∀ u ≤ r, ω u = ω' u) : ω ∈ bridgeHalfGood ν r ↔ ω' ∈ bridgeHalfGood ν r := by
  have hA : ∀ k (q : ℚ), (q : ℝ) ≤ r → GMCTilings.clockApprox ν ((1 / 2) ^ k) ω (q : ℝ).toNNReal =
      GMCTilings.clockApprox ν ((1 / 2) ^ k) ω' (q : ℝ).toNNReal := fun k q hq =>
    GMCTilings.clockApprox_congr ν (GMCTilings.dyadic_pos k) ω fun u hu =>
      h u (hu.trans (Real.toNNReal_le_iff_le_coe.2 hq))
  have hF : ∀ (q : ℚ), (q : ℝ) ≤ r → pcafClock ν ω (q : ℝ).toNNReal = pcafClock ν ω' (q : ℝ).toNNReal :=
    fun q hq => pcafClock_congr ν fun u hu => h u (hu.trans (Real.toNNReal_le_iff_le_coe.2 hq))
  unfold bridgeHalfGood PCAF.cauchyRatOn
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun m => ?_, fun q q' hq hqq' hq' => ?_⟩
    · obtain ⟨K, hK⟩ := h1 m
      exact ⟨K, fun j k hj hk q hq0 hqr => by rw [← hA j q hqr, ← hA k q hqr]; exact hK j k hj hk q hq0 hqr⟩
    · have hqr : (q : ℝ) ≤ r := (show (q : ℝ) ≤ q' by exact_mod_cast hqq'.le).trans hq'
      rw [← hF q hqr, ← hF q' hq']; exact h2 q q' hq hqq' hq'
  · rintro ⟨h1, h2⟩
    refine ⟨fun m => ?_, fun q q' hq hqq' hq' => ?_⟩
    · obtain ⟨K, hK⟩ := h1 m
      exact ⟨K, fun j k hj hk q hq0 hqr => by rw [hA j q hqr, hA k q hqr]; exact hK j k hj hk q hq0 hqr⟩
    · have hqr : (q : ℝ) ≤ r := (show (q : ℝ) ≤ q' by exact_mod_cast hqq'.le).trans hq'
      rw [hF q hqr, hF q' hq']; exact h2 q q' hq hqq' hq'

/-- An event that is Borel and depends only on `ω|[0,r]` is `𝓕⁰_r`-measurable. -/
theorem measurableSet_pathSigma_of_congr {S : Set (BrownianPath d)} (hS : MeasurableSet S) {r : ℝ≥0}
    (h : ∀ ω ω' : BrownianPath d, (∀ u ≤ r, ω u = ω' u) → (ω ∈ S ↔ ω' ∈ S)) : MeasurableSet[pathSigma d r] S := by
  have hm := PCAF.measurable_stopPath_pathSigma (d := d) r hS
  have e : PCAF.stopPath r ⁻¹' S = S := by
    ext ω
    exact h (PCAF.stopPath r ω) ω fun u hu => by simp [PCAF.stopPath, min_eq_left hu]
  rwa [e] at hm

theorem scalePath_eqOn {c r : ℝ≥0} {ω ω' : BrownianPath d} (h : ∀ u ≤ c ^ 2 * r, ω u = ω' u) :
    ∀ u ≤ r, GMCTilings.scalePath 0 c ω u = GMCTilings.scalePath 0 c ω' u := by
  intro u hu
  simp only [GMCTilings.scalePath_apply]
  rw [h _ (mul_le_mul_of_nonneg_left hu (zero_le))]

/-- The good event of (D5) on `[0, c² r]`. -/
def scaleGood (ν : Measure (Euc d)) (c r : ℝ≥0) : Set (BrownianPath d) :=
  bridgeHalfGood ν (c ^ 2 * r) ∩ (GMCTilings.scalePath 0 c ⁻¹' bridgeHalfGood (GMCTilings.scaleMeasure 0 c ν) r) ∩
    {ω | ∀ q : ℚ, 0 ≤ q → (q : ℝ) ≤ r → pcafClock ν ω (c ^ 2 * (q : ℝ).toNNReal) =
      pcafClock (GMCTilings.scaleMeasure 0 c ν) (GMCTilings.scalePath 0 c ω) (q : ℝ).toNNReal}

theorem measurableSet_scaleGood (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] (c r : ℝ≥0)
    [IsLocallyFiniteMeasure (GMCTilings.scaleMeasure 0 c ν)] :
    MeasurableSet[pathSigma d (c ^ 2 * r)] (scaleGood ν c r) := by
  refine measurableSet_pathSigma_of_congr ?_ fun ω ω' h => ?_
  · refine ((pathSigma_le d _ _ (measurableSet_bridgeHalfGood ν _)).inter
      ((measurable_scalePath 0 c) (pathSigma_le d _ _ (measurableSet_bridgeHalfGood _ r)))).inter ?_
    have e : {ω : BrownianPath d | ∀ q : ℚ, 0 ≤ q → (q : ℝ) ≤ r → pcafClock ν ω (c ^ 2 * (q : ℝ).toNNReal) =
        pcafClock (GMCTilings.scaleMeasure 0 c ν) (GMCTilings.scalePath 0 c ω) (q : ℝ).toNNReal} =
        ⋂ q : ℚ, {ω | 0 ≤ q → (q : ℝ) ≤ r → pcafClock ν ω (c ^ 2 * (q : ℝ).toNNReal) =
          pcafClock (GMCTilings.scaleMeasure 0 c ν) (GMCTilings.scalePath 0 c ω) (q : ℝ).toNNReal} := by
      ext ω; simp only [mem_ofPred_eq, mem_iInter]
    rw [e]
    refine MeasurableSet.iInter fun q => ?_
    by_cases hq : 0 ≤ q ∧ (q : ℝ) ≤ r
    · have e2 : {ω : BrownianPath d | 0 ≤ q → (q : ℝ) ≤ r → pcafClock ν ω (c ^ 2 * (q : ℝ).toNNReal) =
          pcafClock (GMCTilings.scaleMeasure 0 c ν) (GMCTilings.scalePath 0 c ω) (q : ℝ).toNNReal} =
          {ω | pcafClock ν ω (c ^ 2 * (q : ℝ).toNNReal) =
            pcafClock (GMCTilings.scaleMeasure 0 c ν) (GMCTilings.scalePath 0 c ω) (q : ℝ).toNNReal} := by
        ext ω; simp only [mem_ofPred_eq]; exact ⟨fun h => h hq.1 hq.2, fun h _ _ => h⟩
      rw [e2]
      exact measurableSet_eq_fun (PCAF.measurable_pcafClock _)
        ((PCAF.measurable_pcafClock _).comp (measurable_scalePath 0 c))
    · have e2 : {ω : BrownianPath d | 0 ≤ q → (q : ℝ) ≤ r → pcafClock ν ω (c ^ 2 * (q : ℝ).toNNReal) =
          pcafClock (GMCTilings.scaleMeasure 0 c ν) (GMCTilings.scalePath 0 c ω) (q : ℝ).toNNReal} = univ := by
        ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true]; intro h1 h2; exact absurd ⟨h1, h2⟩ hq
      rw [e2]; exact MeasurableSet.univ
  · have hs := scalePath_eqOn h
    unfold scaleGood
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
    rw [mem_bridgeHalfGood_congr ν h, mem_bridgeHalfGood_congr _ hs]
    refine and_congr_right fun _ => forall_congr' fun q => imp_congr_right fun _ => imp_congr_right fun hqr => ?_
    have hq1 : c ^ 2 * (q : ℝ).toNNReal ≤ c ^ 2 * r := mul_le_mul_of_nonneg_left (Real.toNNReal_le_iff_le_coe.2 hqr) (zero_le)
    rw [pcafClock_congr ν fun u hu => h u (hu.trans hq1),
      pcafClock_congr _ fun u hu => hs u (hu.trans (Real.toNNReal_le_iff_le_coe.2 hqr))]

/-- On `scaleGood ν c r`, `F^ν_{c²s}(ω) = F^{ν^{[c]}}_s(ω^{(c)})` for all `s ≤ r` (continuity from the rational times). -/
theorem ScaleGood.eq {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {c r : ℝ≥0}
    [IsLocallyFiniteMeasure (GMCTilings.scaleMeasure 0 c ν)] {ω : BrownianPath d} (hω : ω ∈ scaleGood ν c r)
    {s : ℝ≥0} (hs : s ≤ r) :
    pcafClock ν ω (c ^ 2 * s) = pcafClock (GMCTilings.scaleMeasure 0 c ν) (GMCTilings.scalePath 0 c ω) s := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hω
  have hf : ContinuousOn (fun u : ℝ≥0 => pcafClock ν ω (c ^ 2 * u)) (Icc 0 r) :=
    (CauchyRatOn.continuousOn h1.1).comp (continuous_const.mul continuous_id).continuousOn
      fun u hu => ⟨zero_le, mul_le_mul_of_nonneg_left hu.2 zero_le⟩
  have hg := CauchyRatOn.continuousOn h2.1
  obtain ⟨q, hq, hqlim⟩ := PCAF.exists_seq_rat_le_tendsto s
  have hqin : Tendsto (fun i => ((q i : ℝ)).toNNReal) atTop (𝓝[Icc 0 r] s) :=
    tendsto_nhdsWithin_iff.2 ⟨hqlim, Eventually.of_forall fun i =>
      ⟨zero_le, (Real.toNNReal_le_iff_le_coe.2 (hq i).2).trans hs⟩⟩
  have hs' : s ∈ Icc (0 : ℝ≥0) r := ⟨zero_le, hs⟩
  refine tendsto_nhds_unique ((hf s hs').tendsto.comp hqin) (((hg s hs').tendsto.comp hqin).congr fun i => ?_)
  exact (h3 (q i) (hq i).1 ((hq i).2.trans (by exact_mod_cast hs))).symm

theorem revPath_scalePath (c t : ℝ≥0) (ω : BrownianPath d) :
    revPath t (GMCTilings.scalePath 0 c ω) = GMCTilings.scalePath 0 c (revPath (c ^ 2 * t) ω) := by
  ext1 u
  simp only [revPath_apply, GMCTilings.scalePath_apply, mul_tsub]

/-- A scaled `𝒦_pb` measure: `F^{ν^{[c]}}` is strictly increasing from every start if `F^ν` is (`kato_scale`). -/
theorem ae_bm_mem_scaleGood (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsAdmissible ν) {c : ℝ≥0} (hc : 0 < c)
    (hν' : IsAdmissible (GMCTilings.scaleMeasure 0 c ν)) (z : Euc d) (r : ℝ≥0) :
    ∀ᵐ ω ∂(bm z), ω ∈ scaleGood ν c r := by
  have := hν.1.1
  have := hν'.1.1
  have hA := ae_mem_bridgeHalfGood hd hν z (c ^ 2 * r)
  have hB : ∀ᵐ ω ∂(bm z), GMCTilings.scalePath 0 c ω ∈ bridgeHalfGood (GMCTilings.scaleMeasure 0 c ν) r := by
    have h := ae_mem_bridgeHalfGood hd hν' ((c : ℝ)⁻¹ • (z - 0)) r
    rw [← bm_map_scalePath 0 z hc] at h
    exact ae_of_ae_map (measurable_scalePath 0 c).aemeasurable h
  filter_upwards [hA, hB, kato_scale hd hν.1 hc 0 z] with ω h1 h2 h3
  exact ⟨⟨h1, h2⟩, fun q _ _ => h3 _⟩

/-- **Proposition L3.7 (D5)** (blueprint L3): for admissible `ν` and `ν^{[c]}` (GMCTilings' `scaleMeasure 0 c`),
`P_{x,y,c²t}`-a.s., `F^ν_{c²s}(ω) = F^{ν^{[c]}}_s(ω^{(c)})` for all `s ∈ [0,t]`, `ω^{(c)} = c^{−1} ω(c² ·)`. -/
theorem ae_bridge_pcafClock_scale (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsAdmissible ν) {c : ℝ≥0} (hc : 0 < c)
    (hν' : IsAdmissible (GMCTilings.scaleMeasure 0 c ν)) (x y : Euc d) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂(bridge x y (c ^ 2 * t)), ∀ s ≤ t,
      pcafClock ν ω (c ^ 2 * s) = pcafClock (GMCTilings.scaleMeasure 0 c ν) (GMCTilings.scalePath 0 c ω) s := by
  have := hν.1.1
  have := hν'.1.1
  set ν' := GMCTilings.scaleMeasure 0 c ν with hν'def
  set T : ℝ≥0 := c ^ 2 * t with hT
  set r : ℝ≥0 := t / 2 with hr
  have hc2 : 0 < c ^ 2 := pow_pos hc 2
  have hTpos : 0 < T := mul_pos hc2 ht
  have hrt : r < t := NNReal.half_lt_self ht.ne'
  have hR : c ^ 2 * r < T := mul_lt_mul_of_pos_left hrt hc2
  have hT2 : T / 2 = c ^ 2 * r := by rw [hT, hr, mul_div_assoc]
  have htr : t - r = r := by
    rw [hr]; ext; rw [NNReal.coe_sub (NNReal.half_le_self t)]; push_cast; ring
  have hA1 : ∀ᵐ ω ∂(bridge x y T), ω ∈ scaleGood ν c r :=
    ae_bridge_of_ae_bm x y hR (measurableSet_scaleGood ν c r) (ae_bm_mem_scaleGood hd hν hc hν' x r)
  have hA2 : ∀ᵐ ω ∂(bridge x y T), revPath T ω ∈ scaleGood ν c r := by
    have h := ae_bridge_of_ae_bm y x hR (measurableSet_scaleGood ν c r) (ae_bm_mem_scaleGood hd hν hc hν' y r)
    rw [← bridge_map_revPath x y hTpos] at h
    exact ae_of_ae_map (measurable_revPath T).aemeasurable h
  have hB1 := ae_bridge_clock hd hν x y hTpos
  have hB2 : ∀ᵐ ω ∂(bridge x y T), ∀ s : ℝ≥0, t / 2 ≤ s → s ≤ t →
      pcafClock ν' (GMCTilings.scalePath 0 c ω) s +
          pcafClock ν' (revPath t (GMCTilings.scalePath 0 c ω)) (t - s) =
        pcafClock ν' (GMCTilings.scalePath 0 c ω) (t / 2) +
          pcafClock ν' (revPath t (GMCTilings.scalePath 0 c ω)) (t / 2) := by
    have h := ae_bridge_clock hd hν' ((c : ℝ)⁻¹ • x) ((c : ℝ)⁻¹ • y) ht
    have hTt : T / c ^ 2 = t := by rw [hT, mul_div_cancel_left₀ _ hc2.ne']
    rw [← hTt, ← bridge_map_scalePath x y hTpos hc] at h
    filter_upwards [ae_of_ae_map (measurable_scalePath 0 c).aemeasurable h] with ω hω
    rw [hTt] at hω
    exact hω.2.2.2
  filter_upwards [hA1, hA2, hB1, hB2] with ω hω hω' h1 h2 s hs
  rcases le_total s r with hsr | hrs
  · exact ScaleGood.eq hω hsr
  · have hcs : T / 2 ≤ c ^ 2 * s := by rw [hT2]; exact mul_le_mul_of_nonneg_left hrs zero_le
    have hcsT : c ^ 2 * s ≤ T := mul_le_mul_of_nonneg_left hs zero_le
    have e1 := h1.2.2.2 (c ^ 2 * s) hcs hcsT
    have e2 := h2 s (by rw [← hr]; exact hrs) hs
    rw [revPath_scalePath] at e2
    have hts : t - s ≤ r := by rw [← htr]; exact tsub_le_tsub_left hrs t
    have hTs : T - c ^ 2 * s = c ^ 2 * (t - s) := by rw [hT, mul_tsub]
    have k1 := ScaleGood.eq hω' hts
    have k2 := ScaleGood.eq hω' (le_refl r)
    have k3 := ScaleGood.eq hω (le_refl r)
    rw [hT2, hTs, k1, k2, k3] at e1
    rw [← hr] at e2
    have hX : pcafClock ν' (GMCTilings.scalePath 0 c (revPath T ω)) (t - s) ≠ ⊤ := by
      rw [← k1]; exact PCAF.cauchyRatOn.pcafClock_ne_top hω'.1.1.1 (mul_le_mul_of_nonneg_left hts zero_le)
    exact (ENNReal.add_left_inj hX).1 (e1.trans e2.symm)

end LBMHigherDim
