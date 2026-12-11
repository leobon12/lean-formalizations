import LBMHigherDim.PCAF.Density

/-!
# Time reversal of the clock (blueprint L2, Theorem L2.10(h))

For `T ≥ 0` and `P_Leb = ∫ P_x dx`-a.e. path: `F_T(ω) − F_{T−s}(ω) = F_s(ω̂^T)` for all `s ≤ T`, `ω̂^T = ω((T − ·)₊)`.
The identity holds for each mollified clock and every path (substitution `u = T − v`); the dyadic approximations converge on
`[0,T]` on the stop-invariant set `cauchyRatOn ν T` (uniform Cauchy on rational times of `[0,T]`), which has full `P_x`-measure
for every `x`, and the reversed path lies in it `P_Leb`-a.e. by Lemma L2.11 (`BMReversal`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim.PCAF

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ} {ν : Measure (Euc d)}

/-- The mollified clock reverses exactly: `A^ε_T(ω) − A^ε_{T−s}(ω) = A^ε_s(ω̂^T)` for `s ≤ T`. -/
theorem clockApprox_revPath [IsLocallyFiniteMeasure ν] {ε : ℝ} (hε : 0 < ε) (ω : BrownianPath d) {s T : ℝ≥0}
    (hsT : s ≤ T) :
    clockApprox ν ε ω T - clockApprox ν ε ω (T - s) = clockApprox ν ε (revPath T ω) s := by
  have hc : Continuous fun u : ℝ => mollDens ν ε (ω u.toNNReal) := continuous_mollDens_toNNReal ν hε ω
  unfold clockApprox
  change (∫ u in (0 : ℝ)..T, mollDens ν ε (ω u.toNNReal)) - (∫ u in (0 : ℝ)..((T - s : ℝ≥0) : ℝ),
    mollDens ν ε (ω u.toNNReal)) = ∫ u in (0 : ℝ)..s, mollDens ν ε (revPath T ω u.toNNReal)
  rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have hsub : ((T - s : ℝ≥0) : ℝ) = (T : ℝ) - s := NNReal.coe_sub hsT
  rw [hsub]
  have := intervalIntegral.integral_comp_sub_left (fun u : ℝ => mollDens ν ε (ω u.toNNReal)) (a := 0) (b := (s : ℝ)) (T : ℝ)
  rw [sub_zero] at this
  rw [← this]
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le s.coe_nonneg] at hv
  simp only [revPath_apply]
  congr 2
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (by linarith [hv.2, hsT, (show (s : ℝ) ≤ T by exact_mod_cast hsT)]),
    NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.mpr (hv.2.trans (by exact_mod_cast hsT))),
    Real.coe_toNNReal _ hv.1]

/-- The dyadic approximations are uniformly Cauchy on the rational times of `[0,T]`. -/
def cauchyRatOn (ν : Measure (Euc d)) (T : ℝ≥0) (ω : BrownianPath d) : Prop :=
  ∀ m : ℕ, ∃ K : ℕ, ∀ j k : ℕ, K ≤ j → K ≤ k → ∀ q : ℚ, 0 ≤ q → (q : ℝ) ≤ T →
    |clockApprox ν ((1 / 2) ^ j) ω (q : ℝ).toNNReal - clockApprox ν ((1 / 2) ^ k) ω (q : ℝ).toNNReal| ≤ 1 / ((m : ℝ) + 1)

theorem measurableSet_cauchyRatOn [IsLocallyFiniteMeasure ν] (T : ℝ≥0) :
    MeasurableSet {ω : BrownianPath d | cauchyRatOn ν T ω} := by
  have e : {ω : BrownianPath d | cauchyRatOn ν T ω} = ⋂ m : ℕ, ⋃ K : ℕ, ⋂ j : ℕ, ⋂ k : ℕ, ⋂ q : ℚ,
      {ω : BrownianPath d | (K ≤ j ∧ K ≤ k ∧ 0 ≤ q ∧ (q : ℝ) ≤ T) →
        ω ∈ {ω : BrownianPath d | |clockApprox ν ((1 / 2) ^ j) ω (q : ℝ).toNNReal -
          clockApprox ν ((1 / 2) ^ k) ω (q : ℝ).toNNReal| ≤ 1 / ((m : ℝ) + 1)}} := by
    ext ω
    simp only [Set.mem_ofPred_eq, cauchyRatOn, mem_iInter, mem_iUnion]
    constructor
    · intro h m; obtain ⟨K, hK⟩ := h m; exact ⟨K, fun j k q hc => hK j k hc.1 hc.2.1 q hc.2.2.1 hc.2.2.2⟩
    · intro h m; obtain ⟨K, hK⟩ := h m; exact ⟨K, fun j k h1 h2 q h3 h4 => hK j k q ⟨h1, h2, h3, h4⟩⟩
  rw [e]
  refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun K => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun k => MeasurableSet.iInter fun q => measurableSet_imp_const _ ?_
  exact measurableSet_le ((measurable_clockApprox_path ν (dyadic_pos j) _).sub
    (measurable_clockApprox_path ν (dyadic_pos k) _)).abs measurable_const

theorem cauchyRatOn_stopPath (ν : Measure (Euc d)) (T : ℝ≥0) (ω : BrownianPath d) :
    cauchyRatOn ν T (stopPath T ω) ↔ cauchyRatOn ν T ω := by
  have h : ∀ i (q : ℚ), (q : ℝ) ≤ T → clockApprox ν ((1 / 2) ^ i) (stopPath T ω) (q : ℝ).toNNReal =
      clockApprox ν ((1 / 2) ^ i) ω (q : ℝ).toNNReal := fun i q hq =>
    clockApprox_congr ν (dyadic_pos i) _ fun u hu => by
      rw [stopPath_apply, min_eq_left (hu.trans (Real.toNNReal_le_iff_le_coe.mpr hq))]
  unfold cauchyRatOn
  constructor
  · intro H m; obtain ⟨K, hK⟩ := H m
    exact ⟨K, fun j k hj hk q hq0 hqT => by rw [← h j q hqT, ← h k q hqT]; exact hK j k hj hk q hq0 hqT⟩
  · intro H m; obtain ⟨K, hK⟩ := H m
    exact ⟨K, fun j k hj hk q hq0 hqT => by rw [h j q hqT, h k q hqT]; exact hK j k hj hk q hq0 hqT⟩

theorem ClockExists.cauchyRatOn [IsLocallyFiniteMeasure ν] {ω : BrownianPath d} (hω : ClockExists ν ω) (T : ℝ≥0) :
    cauchyRatOn ν T ω := by
  have := (exists_tendstoLocallyUniformly_iff fun k => continuous_clockApprox ν (dyadic_pos k) ω).mp hω
  intro m
  obtain ⟨n, hn⟩ := exists_nat_ge (T : ℝ)
  obtain ⟨K, hK⟩ := this n m
  exact ⟨K, fun j k hj hk q hq0 hqT => hK j k q hj hk hq0 (by exact_mod_cast hqT.trans hn)⟩

theorem exists_seq_rat_le_tendsto (s : ℝ≥0) :
    ∃ q : ℕ → ℚ, (∀ i, 0 ≤ q i ∧ (q i : ℝ) ≤ s) ∧ Tendsto (fun i => ((q i : ℝ)).toNNReal) atTop (𝓝 s) := by
  have hex : ∀ i : ℕ, ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) ≤ s ∧ (s : ℝ) - 1 / ((i : ℝ) + 1) ≤ q := by
    intro i
    rcases (s.coe_nonneg).eq_or_lt with h | h
    · exact ⟨0, le_rfl, by rw [← h]; simp, by rw [← h]; simp; positivity⟩
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 ((s : ℝ) - 1 / ((i : ℝ) + 1)) < s from
        max_lt h (by have : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
                     linarith))
      refine ⟨q, ?_, hq2.le, (le_max_right _ _).trans hq1.le⟩
      have : (0 : ℝ) ≤ q := (le_max_left _ _).trans hq1.le
      exact_mod_cast this
  choose q hq0 hqs hqlow using hex
  refine ⟨q, fun i => ⟨hq0 i, hqs i⟩, ?_⟩
  rw [← NNReal.tendsto_coe]
  have hlim : Tendsto (fun i : ℕ => (s : ℝ) - 1 / ((i : ℝ) + 1)) atTop (𝓝 s) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub (s : ℝ)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds (fun i => ?_) (fun i => ?_)
  · rw [Real.coe_toNNReal _ (by exact_mod_cast hq0 i)]; exact hqlow i
  · rw [Real.coe_toNNReal _ (by exact_mod_cast hq0 i)]; exact hqs i

/-- On `cauchyRatOn ν T`, the dyadic approximations converge at every `s ≤ T` (to the limsup clock). -/
theorem cauchyRatOn.tendsto [IsLocallyFiniteMeasure ν] {T : ℝ≥0} {ω : BrownianPath d} (hω : cauchyRatOn ν T ω)
    {s : ℝ≥0} (hs : s ≤ T) :
    Tendsto (fun k : ℕ => ENNReal.ofReal (clockApprox ν ((1 / 2) ^ k) ω s)) atTop (𝓝 (pcafClock ν ω s)) := by
  obtain ⟨q, hq, hqlim⟩ := exists_seq_rat_le_tendsto s
  have hcauchy : CauchySeq fun k : ℕ => clockApprox ν ((1 / 2) ^ k) ω s := by
    rw [Metric.cauchySeq_iff']
    intro η hη
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hη
    obtain ⟨K, hK⟩ := hω m
    refine ⟨K, fun j hj => ?_⟩
    rw [Real.dist_eq]
    have hl : Tendsto (fun i => |clockApprox ν ((1 / 2) ^ j) ω ((q i : ℝ)).toNNReal -
        clockApprox ν ((1 / 2) ^ K) ω ((q i : ℝ)).toNNReal|) atTop
        (𝓝 |clockApprox ν ((1 / 2) ^ j) ω s - clockApprox ν ((1 / 2) ^ K) ω s|) :=
      ((((continuous_clockApprox ν (dyadic_pos j) ω).tendsto s).comp hqlim).sub
        (((continuous_clockApprox ν (dyadic_pos K) ω).tendsto s).comp hqlim)).abs
    have hle : |clockApprox ν ((1 / 2) ^ j) ω s - clockApprox ν ((1 / 2) ^ K) ω s| ≤ 1 / ((m : ℝ) + 1) :=
      le_of_tendsto' hl fun i => hK j K hj le_rfl (q i) (hq i).1 ((hq i).2.trans (by exact_mod_cast hs))
    linarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have h1 := ENNReal.tendsto_ofReal hL
  have h2 : pcafClock ν ω s = ENNReal.ofReal L := by unfold pcafClock; exact h1.limsup_eq
  rw [h2]; exact h1

theorem cauchyRatOn.pcafClock_ne_top [IsLocallyFiniteMeasure ν] {T : ℝ≥0} {ω : BrownianPath d}
    (hω : cauchyRatOn ν T ω) {s : ℝ≥0} (hs : s ≤ T) : pcafClock ν ω s ≠ ⊤ := by
  intro htop
  have h := hω.tendsto hs
  rw [htop] at h
  have hb : ∀ᶠ k : ℕ in atTop, ENNReal.ofReal (clockApprox ν ((1 / 2) ^ k) ω s) < ⊤ :=
    Eventually.of_forall fun k => ENNReal.ofReal_lt_top
  -- a sequence of finite values converging to `⊤` is unbounded; compare with the Cauchy bound
  obtain ⟨K, hK⟩ := hω 0
  have hbd : ∀ k ≥ K, ENNReal.ofReal (clockApprox ν ((1 / 2) ^ k) ω s) ≤
      ENNReal.ofReal (clockApprox ν ((1 / 2) ^ K) ω s + 1) := by
    intro k hk
    obtain ⟨q, hq, hqlim⟩ := exists_seq_rat_le_tendsto s
    have hl : Tendsto (fun i => |clockApprox ν ((1 / 2) ^ k) ω ((q i : ℝ)).toNNReal -
        clockApprox ν ((1 / 2) ^ K) ω ((q i : ℝ)).toNNReal|) atTop
        (𝓝 |clockApprox ν ((1 / 2) ^ k) ω s - clockApprox ν ((1 / 2) ^ K) ω s|) :=
      ((((continuous_clockApprox ν (dyadic_pos k) ω).tendsto s).comp hqlim).sub
        (((continuous_clockApprox ν (dyadic_pos K) ω).tendsto s).comp hqlim)).abs
    have hle := le_of_tendsto' hl fun i => hK k K hk le_rfl (q i) (hq i).1 ((hq i).2.trans (by exact_mod_cast hs))
    simp only [Nat.cast_zero, zero_add, div_one] at hle
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp hle).2])
  have := (h.eventually (lt_mem_nhds (ENNReal.ofReal_lt_top (r := clockApprox ν ((1 / 2) ^ K) ω s + 1)))).and
    (eventually_ge_atTop K)
  obtain ⟨k, hk1, hk2⟩ := this.exists
  exact absurd (hbd k hk2) (not_le.mpr hk1)

/-- **Theorem L2.10(h), time reversal**: for `T ≥ 0`, `P_Leb`-a.e. (i.e. for a.e. start `x`, `P_x`-a.s.):
`F_T(ω) − F_{T−s}(ω) = F_s(ω̂^T)` for all `s ≤ T`. -/
theorem ae_pcafClock_reversal (hd : 2 ≤ d) (hMk : BMMarkovPlus d) (hOcc : BMOccupation d) (hG : GreenBallFacts d)
    (hRev : BMReversal d) (hν : IsKatoPB ν) (T : ℝ≥0) :
    ∀ᵐ x ∂(volume : Measure (Euc d)), ∀ᵐ ω ∂(bm x), ∀ s ≤ T,
      pcafClock ν ω T - pcafClock ν ω (T - s) = pcafClock ν (revPath T ω) s := by
  have := hν.1
  set S : Set (BrownianPath d) := {ω | cauchyRatOn ν T ω} with hS
  have hSm : MeasurableSet S := measurableSet_cauchyRatOn T
  have hnull : ∀ x, bm x Sᶜ = 0 := fun x => by
    refine measure_mono_null (fun ω hω hΛ => hω (ClockExists.cauchyRatOn hΛ T)) ?_
    have h := ae_clockExists hd hMk hOcc hG hν x
    rwa [ae_iff] at h
  -- the reversed path lies in `S`, `P_Leb`-a.e.
  have hrev : ∀ᵐ x ∂(volume : Measure (Euc d)), bm x {ω | revPath T ω ∉ S} = 0 := by
    have hΨ : Measurable (Sᶜ.indicator (1 : BrownianPath d → ℝ≥0∞)) := measurable_one.indicator hSm.compl
    have hR := hRev T _ hΨ
    have e1 : ∀ x, bm x {ω | revPath T ω ∉ S} = ∫⁻ ω, Sᶜ.indicator 1 (revPath T ω) ∂(bm x) := fun x => by
      have : {ω | revPath T ω ∉ S} = revPath T ⁻¹' Sᶜ := rfl
      rw [this, ← lintegral_indicator_one ((measurable_revPath T) hSm.compl)]
      refine lintegral_congr fun ω => ?_
      by_cases h : revPath T ω ∈ S
      · rw [Set.indicator_of_notMem (show ω ∉ revPath T ⁻¹' Sᶜ from fun hh => hh h),
          Set.indicator_of_notMem (show revPath T ω ∉ Sᶜ from fun hh => hh h)]
      · rw [Set.indicator_of_mem (show ω ∈ revPath T ⁻¹' Sᶜ from h),
          Set.indicator_of_mem (show revPath T ω ∈ Sᶜ from h)]; rfl
    have e2 : ∀ x, ∫⁻ ω, Sᶜ.indicator 1 (stopPath T ω) ∂(bm x) = bm x Sᶜ := fun x => by
      rw [← lintegral_indicator_one hSm.compl]
      refine lintegral_congr fun ω => ?_
      by_cases h : ω ∈ S
      · have h' : stopPath T ω ∈ S := (cauchyRatOn_stopPath ν T ω).mpr h
        rw [Set.indicator_of_notMem (show stopPath T ω ∉ Sᶜ from fun hh => hh h'),
          Set.indicator_of_notMem (show ω ∉ Sᶜ from fun hh => hh h)]
      · have h' : stopPath T ω ∉ S := fun hh => h ((cauchyRatOn_stopPath ν T ω).mp hh)
        rw [Set.indicator_of_mem (show stopPath T ω ∈ Sᶜ from h'), Set.indicator_of_mem (show ω ∈ Sᶜ from h)]; rfl
    have hzero : ∫⁻ x, bm x {ω | revPath T ω ∉ S} = 0 := by
      simp_rw [e1]; rw [hR]; simp_rw [e2, hnull]; simp
    have hmeas : Measurable fun x => bm x {ω | revPath T ω ∉ S} := by
      simp_rw [e1]
      exact measurable_lintegral_bm (hΨ.comp (measurable_revPath T))
    exact (lintegral_eq_zero_iff hmeas).mp hzero
  filter_upwards [hrev] with x hx
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hnull x), measure_eq_zero_iff_ae_notMem.mp hx] with ω h1 h2 s hs
  have hω : cauchyRatOn ν T ω := by simpa [hS] using h1
  have hω' : cauchyRatOn ν T (revPath T ω) := by simpa [hS] using h2
  have hTs : T - s ≤ T := tsub_le_self
  have hsT : s ≤ T := hs
  have l1 := hω.tendsto le_rfl
  have l2 := hω.tendsto hTs
  have l3 := hω'.tendsto hsT
  have l12 := ENNReal.Tendsto.sub l1 l2 (Or.inr (hω.pcafClock_ne_top hTs))
  refine tendsto_nhds_unique l12 (l3.congr fun k => ?_)
  rw [← clockApprox_revPath (dyadic_pos k) ω hsT, ENNReal.ofReal_sub _ (clockApprox_nonneg ν (dyadic_pos k) _ _)]

end LBMHigherDim.PCAF
