import LBMHigherDim.LBM.Bridge.Density

/-!
# Theorem 5.15, deterministic part: the dyadic clock on `[0,t]` and the reversed path (blueprint L2, proof of Thm 5.15)

For a path `ω` and `T ≥ 0`:
* `CauchyOn ν T ω`: the dyadic approximations `A^k = A^{2^{−k}}[ν]` are uniformly Cauchy on `[0,T]` (equivalent to
  PCAF's rational form `cauchyRatOn`); then the limsup clock `F = pcafClock ν` is finite, continuous on `[0,T]` and the
  uniform limit of the `A^k` there (`CauchyOn.tendstoUniformlyOn`, `CauchyOn.continuousOn_pcafClock`);
* the identity `A^k_s(ω) = A^k_t(ω) − A^k_{t−s}(ω̂^t)`, `s ≤ t` (PCAF `clockApprox_revPath`) glues `[0,u]` for `ω` and
  `[0,t−u]` for `ω̂^t` into `[0,t]` (`cauchyOn_glue`), and gives `F_t(ω) = F_s(ω) + F_{t−s}(ω̂^t)` (`CauchyOn.pcafClock_add_rev`);
* strict increase on `[0,t]` from strict increase on `[0,u]` for `ω` and on `[0,t−u]` for `ω̂^t` (`strictMonoOn_glue`);
  `StrictRatOn`, the rational (measurable) form of strict increase.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim.BridgeClock

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ} {ν : Measure (Euc d)}

/-- The dyadic approximations are uniformly Cauchy on `[0,T]`. -/
def CauchyOn (ν : Measure (Euc d)) (T : ℝ≥0) (ω : BrownianPath d) : Prop :=
  ∀ m : ℕ, ∃ K : ℕ, ∀ j k : ℕ, K ≤ j → K ≤ k → ∀ s ≤ T,
    |clockApprox ν ((1 / 2) ^ j) ω s - clockApprox ν ((1 / 2) ^ k) ω s| ≤ 1 / ((m : ℝ) + 1)

theorem CauchyOn.cauchyRatOn {T : ℝ≥0} {ω : BrownianPath d} (h : CauchyOn ν T ω) : PCAF.cauchyRatOn ν T ω := by
  intro m
  obtain ⟨K, hK⟩ := h m
  exact ⟨K, fun j k hj hk q _ hqT => hK j k hj hk _ (Real.toNNReal_le_iff_le_coe.mpr hqT)⟩

theorem cauchyOn_of_cauchyRatOn [IsLocallyFiniteMeasure ν] {T : ℝ≥0} {ω : BrownianPath d}
    (h : PCAF.cauchyRatOn ν T ω) : CauchyOn ν T ω := by
  intro m
  obtain ⟨K, hK⟩ := h m
  refine ⟨K, fun j k hj hk s hs => ?_⟩
  obtain ⟨q, hq, hqlim⟩ := PCAF.exists_seq_rat_le_tendsto s
  have hl : Tendsto (fun i => |clockApprox ν ((1 / 2) ^ j) ω ((q i : ℝ)).toNNReal -
      clockApprox ν ((1 / 2) ^ k) ω ((q i : ℝ)).toNNReal|) atTop
      (𝓝 |clockApprox ν ((1 / 2) ^ j) ω s - clockApprox ν ((1 / 2) ^ k) ω s|) :=
    ((((continuous_clockApprox ν (dyadic_pos j) ω).tendsto s).comp hqlim).sub
      (((continuous_clockApprox ν (dyadic_pos k) ω).tendsto s).comp hqlim)).abs
  exact le_of_tendsto' hl fun i => hK j k hj hk (q i) (hq i).1 ((hq i).2.trans (by exact_mod_cast hs))

theorem cauchyOn_iff [IsLocallyFiniteMeasure ν] {T : ℝ≥0} {ω : BrownianPath d} :
    CauchyOn ν T ω ↔ PCAF.cauchyRatOn ν T ω :=
  ⟨CauchyOn.cauchyRatOn, cauchyOn_of_cauchyRatOn⟩

theorem CauchyOn.mono {T T' : ℝ≥0} {ω : BrownianPath d} (h : CauchyOn ν T ω) (hT : T' ≤ T) : CauchyOn ν T' ω := by
  intro m
  obtain ⟨K, hK⟩ := h m
  exact ⟨K, fun j k hj hk s hs => hK j k hj hk s (hs.trans hT)⟩

theorem measurableSet_cauchyOn [IsLocallyFiniteMeasure ν] (T : ℝ≥0) :
    MeasurableSet {ω : BrownianPath d | CauchyOn ν T ω} := by
  have e : {ω : BrownianPath d | CauchyOn ν T ω} = {ω | PCAF.cauchyRatOn ν T ω} := by
    ext ω; exact cauchyOn_iff
  rw [e]; exact PCAF.measurableSet_cauchyRatOn T

theorem cauchyOn_stopPath [IsLocallyFiniteMeasure ν] (T : ℝ≥0) (ω : BrownianPath d) :
    CauchyOn ν T (stopPath T ω) ↔ CauchyOn ν T ω := by
  rw [cauchyOn_iff, cauchyOn_iff]
  exact PCAF.cauchyRatOn_stopPath ν T ω

/-- `A^ε_s(ω) = A^ε_t(ω) − A^ε_{t−s}(ω̂^t)` for `s ≤ t`. -/
theorem clockApprox_eq_rev [IsLocallyFiniteMeasure ν] {ε : ℝ} (hε : 0 < ε) (ω : BrownianPath d) {s t : ℝ≥0}
    (hs : s ≤ t) : clockApprox ν ε ω s = clockApprox ν ε ω t - clockApprox ν ε (revPath t ω) (t - s) := by
  have h := PCAF.clockApprox_revPath (ν := ν) hε ω (tsub_le_self : t - s ≤ t)
  rw [tsub_tsub_cancel_of_le hs] at h
  change _ = _ - clockApprox ν ε (PCAF.revPath t ω) (t - s)
  linarith

private theorem three_bound (m : ℕ) : 3 * (1 / (((3 * m + 2 : ℕ) : ℝ) + 1)) = 1 / ((m : ℝ) + 1) := by
  push_cast
  field_simp
  ring

private theorem two_bound (m : ℕ) : 2 * (1 / (((2 * m + 1 : ℕ) : ℝ) + 1)) = 1 / ((m : ℝ) + 1) := by
  push_cast
  field_simp
  ring

/-- Uniform Cauchy on `[0,t]` passes to the reversed path `ω̂^t`. -/
theorem CauchyOn.rev [IsLocallyFiniteMeasure ν] {t : ℝ≥0} {ω : BrownianPath d} (h : CauchyOn ν t ω) :
    CauchyOn ν t (revPath t ω) := by
  intro m
  obtain ⟨K, hK⟩ := h (2 * m + 1)
  refine ⟨K, fun j k hj hk s hs => ?_⟩
  have e : ∀ i, clockApprox ν ((1 / 2) ^ i) (LBMHigherDim.revPath t ω) s =
      clockApprox ν ((1 / 2) ^ i) ω t - clockApprox ν ((1 / 2) ^ i) ω (t - s) := fun i =>
    (PCAF.clockApprox_revPath (ν := ν) (dyadic_pos i) ω hs).symm
  rw [e j, e k]
  have h1 := abs_le.mp (hK j k hj hk t le_rfl)
  have h2 := abs_le.mp (hK j k hj hk (t - s) tsub_le_self)
  have h3 := two_bound m
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Gluing**: uniform Cauchy on `[0,u]` for `ω` and on `[0,t−u]` for `ω̂^t` give uniform Cauchy on `[0,t]`. -/
theorem cauchyOn_glue [IsLocallyFiniteMeasure ν] {u t : ℝ≥0} (hu : u ≤ t) {ω : BrownianPath d}
    (h1 : CauchyOn ν u ω) (h2 : CauchyOn ν (t - u) (revPath t ω)) : CauchyOn ν t ω := by
  intro m
  obtain ⟨K₁, hK₁⟩ := h1 (3 * m + 2)
  obtain ⟨K₂, hK₂⟩ := h2 (3 * m + 2)
  have h3 := three_bound m
  refine ⟨max K₁ K₂, fun j k hj hk s hs => ?_⟩
  rcases le_total s u with hsu | hus
  · refine (hK₁ j k (le_of_max_le_left hj) (le_of_max_le_left hk) s hsu).trans ?_
    have : (0 : ℝ) ≤ 1 / (((3 * m + 2 : ℕ) : ℝ) + 1) := by positivity
    linarith
  · -- `A_s(ω) = A_u(ω) + A_{t−u}(ω̂) − A_{t−s}(ω̂)`
    have e : ∀ i, clockApprox ν ((1 / 2) ^ i) ω s = clockApprox ν ((1 / 2) ^ i) ω u +
        clockApprox ν ((1 / 2) ^ i) (revPath t ω) (t - u) - clockApprox ν ((1 / 2) ^ i) (revPath t ω) (t - s) := by
      intro i
      rw [clockApprox_eq_rev (dyadic_pos i) ω hs, clockApprox_eq_rev (dyadic_pos i) ω hu]
      ring
    rw [e j, e k]
    have a1 := abs_le.mp (hK₁ j k (le_of_max_le_left hj) (le_of_max_le_left hk) u le_rfl)
    have a2 := abs_le.mp (hK₂ j k (le_of_max_le_right hj) (le_of_max_le_right hk) (t - u) le_rfl)
    have a3 := abs_le.mp (hK₂ j k (le_of_max_le_right hj) (le_of_max_le_right hk) (t - s)
      (tsub_le_tsub_left hus t))
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

section Limits

variable [IsLocallyFiniteMeasure ν] {T : ℝ≥0} {ω : BrownianPath d}

theorem CauchyOn.tendsto (h : CauchyOn ν T ω) {s : ℝ≥0} (hs : s ≤ T) :
    Tendsto (fun k : ℕ => ENNReal.ofReal (clockApprox ν ((1 / 2) ^ k) ω s)) atTop (𝓝 (pcafClock ν ω s)) :=
  h.cauchyRatOn.tendsto hs

theorem CauchyOn.pcafClock_ne_top (h : CauchyOn ν T ω) {s : ℝ≥0} (hs : s ≤ T) : pcafClock ν ω s ≠ ⊤ :=
  h.cauchyRatOn.pcafClock_ne_top hs

theorem CauchyOn.tendsto_toReal (h : CauchyOn ν T ω) {s : ℝ≥0} (hs : s ≤ T) :
    Tendsto (fun k : ℕ => clockApprox ν ((1 / 2) ^ k) ω s) atTop (𝓝 (pcafClock ν ω s).toReal) := by
  have := (ENNReal.tendsto_toReal (h.pcafClock_ne_top hs)).comp (h.tendsto hs)
  refine this.congr fun k => ?_
  simp only [Function.comp_apply]
  exact ENNReal.toReal_ofReal (clockApprox_nonneg ν (dyadic_pos k) ω s)

/-- On `CauchyOn ν T`, `A^k → F` uniformly on `[0,T]`. -/
theorem CauchyOn.tendstoUniformlyOn (h : CauchyOn ν T ω) :
    TendstoUniformlyOn (fun (k : ℕ) s => clockApprox ν ((1 / 2) ^ k) ω s) (fun s => (pcafClock ν ω s).toReal)
      atTop (Icc 0 T) := by
  refine UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto ?_ fun s hs => h.tendsto_toReal hs.2
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨K, hK⟩ := h m
  exact ⟨K, fun j hj k hk s hs => (le_of_eq_of_le (Real.dist_eq _ _) (hK j k hj hk s hs.2)).trans_lt hm⟩

theorem CauchyOn.continuousOn (h : CauchyOn ν T ω) :
    ContinuousOn (fun s => (pcafClock ν ω s).toReal) (Icc 0 T) :=
  h.tendstoUniformlyOn.continuousOn (Eventually.of_forall fun k =>
    (continuous_clockApprox ν (dyadic_pos k) ω).continuousOn).frequently

theorem CauchyOn.continuousOn_pcafClock (h : CauchyOn ν T ω) : ContinuousOn (pcafClock ν ω) (Icc 0 T) := by
  refine (ENNReal.continuous_ofReal.comp_continuousOn h.continuousOn).congr fun s hs => ?_
  simp only [Function.comp_apply]
  exact (ENNReal.ofReal_toReal (h.pcafClock_ne_top hs.2)).symm

theorem CauchyOn.continuous_restrict (h : CauchyOn ν T ω) :
    Continuous fun s : Icc (0 : ℝ≥0) T => (pcafClock ν ω s).toReal :=
  continuousOn_iff_continuous_restrict.mp h.continuousOn

/-- **Reversal of the clock**: on `CauchyOn ν t`, `F_t(ω) = F_s(ω) + F_{t−s}(ω̂^t)` for `s ≤ t`. -/
theorem CauchyOn.pcafClock_add_rev {t : ℝ≥0} (h : CauchyOn ν t ω) {s : ℝ≥0} (hs : s ≤ t) :
    pcafClock ν ω t = pcafClock ν ω s + pcafClock ν (revPath t ω) (t - s) := by
  have hr := h.rev
  have l1 := h.tendsto le_rfl
  have l2 := h.tendsto hs
  have l3 := hr.tendsto (tsub_le_self : t - s ≤ t)
  have l23 := l2.add l3
  refine tendsto_nhds_unique l1 (l23.congr fun k => ?_)
  rw [← ENNReal.ofReal_add (clockApprox_nonneg ν (dyadic_pos k) ω s)
    (clockApprox_nonneg ν (dyadic_pos k) _ _), clockApprox_eq_rev (dyadic_pos k) ω hs]
  congr 1
  ring

end Limits

/-! ### Strict increase -/

/-- Strict increase at rational times of `[0,T]` (a measurable, `𝓕⁰_T`-event). -/
def StrictRatOn (ν : Measure (Euc d)) (T : ℝ≥0) (ω : BrownianPath d) : Prop :=
  ∀ q q' : ℚ, 0 ≤ q → q < q' → (q' : ℝ) ≤ T → pcafClock ν ω (q : ℝ).toNNReal < pcafClock ν ω (q' : ℝ).toNNReal

theorem strictRatOn_of_strictMono {T : ℝ≥0} {ω : BrownianPath d} (h : StrictMono (pcafClock ν ω)) :
    StrictRatOn ν T ω := fun q q' hq hqq' _ =>
  h ((Real.toNNReal_lt_toNNReal_iff_of_nonneg (by exact_mod_cast hq)).mpr (by exact_mod_cast hqq'))

theorem StrictRatOn.strictMonoOn [IsLocallyFiniteMeasure ν] {T : ℝ≥0} {ω : BrownianPath d}
    (h : StrictRatOn ν T ω) : StrictMonoOn (pcafClock ν ω) (Icc 0 T) := by
  intro a ha b hb hab
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hab'
  obtain ⟨q', hq'1, hq'2⟩ := exists_rat_btwn hq2
  have hq0 : (0 : ℝ) ≤ q := a.coe_nonneg.trans hq1.le
  have hmono := PCAF.monotone_pcafClock (ν := ν) ω
  have e1 : a ≤ (q : ℝ).toNNReal := Real.le_toNNReal_iff_coe_le hq0 |>.mpr hq1.le
  have e2 : ((q' : ℝ)).toNNReal ≤ b := Real.toNNReal_le_iff_le_coe.mpr hq'2.le
  calc pcafClock ν ω a ≤ pcafClock ν ω (q : ℝ).toNNReal := hmono e1
    _ < pcafClock ν ω (q' : ℝ).toNNReal :=
        h q q' (by exact_mod_cast hq0) (by exact_mod_cast hq'1) (hq'2.le.trans (by exact_mod_cast hb.2))
    _ ≤ pcafClock ν ω b := hmono e2

/-- **Gluing strict increase**: strict on `[0,u]` for `ω` and on `[0,t−u]` for `ω̂^t`, on `CauchyOn ν t`. -/
theorem strictMonoOn_glue [IsLocallyFiniteMeasure ν] {u t : ℝ≥0} (hu : u ≤ t) {ω : BrownianPath d}
    (hc : CauchyOn ν t ω) (h1 : StrictMonoOn (pcafClock ν ω) (Icc 0 u))
    (h2 : StrictMonoOn (pcafClock ν (revPath t ω)) (Icc 0 (t - u))) : StrictMonoOn (pcafClock ν ω) (Icc 0 t) := by
  have hmono := PCAF.monotone_pcafClock (ν := ν) ω
  -- on `[u,t]`
  have hR : ∀ a b : ℝ≥0, u ≤ a → a < b → b ≤ t → pcafClock ν ω a < pcafClock ν ω b := by
    intro a b hua hab hbt
    refine lt_of_le_of_ne (hmono hab.le) fun heq => ?_
    have ea := hc.pcafClock_add_rev (hab.le.trans hbt)
    have eb := hc.pcafClock_add_rev hbt
    have hfin : pcafClock ν ω a ≠ ⊤ := hc.pcafClock_ne_top (hab.le.trans hbt)
    rw [heq] at ea
    have hcancel : pcafClock ν (revPath t ω) (t - a) = pcafClock ν (revPath t ω) (t - b) := by
      rw [heq] at hfin
      exact (ENNReal.add_right_inj hfin).mp (ea.symm.trans eb)
    have hlt : t - b < t - a := tsub_lt_tsub_left_of_le hbt hab
    exact (h2 ⟨zero_le, tsub_le_tsub_left (hua.trans hab.le) t⟩ ⟨zero_le, tsub_le_tsub_left hua t⟩
      hlt).ne' hcancel
  intro a ha b hb hab
  rcases le_total b u with hbu | hub
  · exact h1 ⟨zero_le, hab.le.trans hbu⟩ ⟨zero_le, hbu⟩ hab
  · rcases le_total u a with hua | hau
    · exact hR a b hua hab hb.2
    · rcases hau.lt_or_eq with hau' | hau'
      · exact (h1 ⟨zero_le, hau⟩ ⟨zero_le, le_rfl⟩ hau').trans_le (hmono hub)
      · subst hau'; exact hR a b le_rfl hab hb.2

theorem pcafClock_stopPath_of_le (ν : Measure (Euc d)) {s T : ℝ≥0} (hs : s ≤ T) (ω : BrownianPath d) :
    pcafClock ν (stopPath T ω) s = pcafClock ν ω s := by
  unfold pcafClock
  congr 1
  funext k
  congr 1
  exact clockApprox_congr ν (dyadic_pos k) _ fun u hu => by rw [stopPath_apply, min_eq_left (hu.trans hs)]

theorem strictRatOn_stopPath (T : ℝ≥0) (ω : BrownianPath d) :
    StrictRatOn ν T (stopPath T ω) ↔ StrictRatOn ν T ω := by
  have e : ∀ q : ℚ, (q : ℝ) ≤ T → pcafClock ν (stopPath T ω) (q : ℝ).toNNReal = pcafClock ν ω (q : ℝ).toNNReal :=
    fun q hq => pcafClock_stopPath_of_le ν (Real.toNNReal_le_iff_le_coe.mpr hq) ω
  constructor
  · intro h q q' hq hqq' hq'T
    have hqT : (q : ℝ) ≤ T := (show (q : ℝ) ≤ q' by exact_mod_cast hqq'.le).trans hq'T
    rw [← e q hqT, ← e q' hq'T]; exact h q q' hq hqq' hq'T
  · intro h q q' hq hqq' hq'T
    have hqT : (q : ℝ) ≤ T := (show (q : ℝ) ≤ q' by exact_mod_cast hqq'.le).trans hq'T
    rw [e q hqT, e q' hq'T]; exact h q q' hq hqq' hq'T

theorem measurableSet_strictRatOn [IsLocallyFiniteMeasure ν] (T : ℝ≥0) :
    MeasurableSet {ω : BrownianPath d | StrictRatOn ν T ω} := by
  have e : {ω : BrownianPath d | StrictRatOn ν T ω} = ⋂ q : ℚ, ⋂ q' : ℚ,
      {ω | (0 ≤ q ∧ q < q' ∧ (q' : ℝ) ≤ T) → pcafClock ν ω (q : ℝ).toNNReal < pcafClock ν ω (q' : ℝ).toNNReal} := by
    ext ω
    simp only [StrictRatOn, mem_setOf_eq, mem_iInter]
    exact ⟨fun h q q' hc => h q q' hc.1 hc.2.1 hc.2.2, fun h q q' h1 h2 h3 => h q q' ⟨h1, h2, h3⟩⟩
  rw [e]
  refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun q' => measurableSet_imp_const _ ?_
  exact measurableSet_lt (PCAF.measurable_pcafClock _) (PCAF.measurable_pcafClock _)

end LBMHigherDim.BridgeClock
