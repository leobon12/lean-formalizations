import LBMHigherDim.LBM.Inputs
import LBMHigherDim.Coupling.StartContinuity

/-!
# Theorem 5.12 (B5): continuity in the start of the law of the pair `(B, F)` (`ClockStartContInput`)

For `ν ∈ 𝒦_pb` (no strict increase needed). Route: LBM-COUPLE's mirror coupling instead of the stability theorem. Under
`P_{x₀}`, `B̄ = mirrorPath m B` has law `P_y` (`coupling_mirror`), `B̄ = B` after the coupling time `τ`, so by additivity on `Λ`
the clocks satisfy `|F_s(B̄) − F_s(B)| ≤ max(F_τ(B), F_τ(B̄))` for all `s` (`abs_clock_mirror_sub_le`), and
`|B̄_s − B_s| ≤ 2|B_s − x₀| + 2|x₀ − y|`, `= 0` for `s ≥ τ`. As `y → x₀`: `τ → 0` (Lemma 5.13) and `F_τ → 0` (Lemma L2.15) in
`P_{x₀}`-probability; along subsequences a.s.; dominated convergence. `pairPath` is a continuous, measurable version of
`pathClockOn` (equal on `Λ`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

theorem continuous_clock_coe (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] (b : BrownianPath d) :
    Continuous fun s => (GMCTilings.clock ν b s : ℝ) := by
  by_cases h : GMCTilings.ClockExists ν b
  · exact h.continuous_coe
  · have e : (fun s => (GMCTilings.clock ν b s : ℝ)) = fun _ => 0 := by
      funext s; rw [GMCTilings.clock_of_not_clockExists h]; rfl
    rw [e]; exact continuous_const

/-- The pair `(B_s, F_s)_{s ≤ T}` with GMCTilings' clock (continuous for every path; `0` off `Λ`). -/
noncomputable def pairPath (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] (T : ℝ≥0) (b : BrownianPath d) : C(Set.Icc (0 : ℝ≥0) T, Euc d × ℝ) :=
  ⟨fun s => (b s, (GMCTilings.clock ν b s : ℝ)),
    (b.continuous.comp continuous_subtype_val).prodMk ((continuous_clock_coe ν b).comp continuous_subtype_val)⟩

open Classical in
theorem clock_coe_eq_ite {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] (b : BrownianPath d) (s : ℝ≥0) :
    (GMCTilings.clock ν b s : ℝ) = if GMCTilings.ClockExists ν b then (pcafClock ν b s).toReal else 0 := by
  split_ifs with h
  · rw [← PCAF.coe_clock_eq_pcafClock h s]; rfl
  · rw [GMCTilings.clock_of_not_clockExists h]; rfl

open Classical in
theorem measurable_pairPath {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] (T : ℝ≥0) :
    Measurable (pairPath ν T) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro s
  have h2 : Measurable fun b : BrownianPath d => (GMCTilings.clock ν b s : ℝ) := by
    have e : (fun b : BrownianPath d => (GMCTilings.clock ν b s : ℝ)) =
        fun b => if GMCTilings.ClockExists ν b then (pcafClock ν b s).toReal else 0 :=
      funext fun b => clock_coe_eq_ite b s
    rw [e]
    exact Measurable.ite PCAF.measurableSet_clockExists (PCAF.measurable_pcafClock _).ennreal_toReal measurable_const
  exact (measurable_eval_path (d := d) (s : ℝ≥0)).prodMk h2

theorem pathClockOn_eq_pairPath {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {b : BrownianPath d}
    (hb : GMCTilings.ClockExists ν b) (T : ℝ≥0) : pathClockOn ν T b = pairPath ν T b := by
  have e : (fun s : Set.Icc (0 : ℝ≥0) T => (b s, (pcafClock ν b s).toReal)) = pairPath ν T b := by
    funext s
    simp only [pairPath, ContinuousMap.coe_mk, ← PCAF.coe_clock_eq_pcafClock hb]
    rfl
  have hc : Continuous fun s : Set.Icc (0 : ℝ≥0) T => (b s, (pcafClock ν b s).toReal) := by
    rw [e]; exact (pairPath ν T b).continuous
  unfold pathClockOn
  rw [dif_pos hc]
  ext1 s
  exact congrFun e s

theorem integral_pathClockOn_eq (hd : 2 ≤ d) {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] (hν : IsKatoPB ν)
    (T : ℝ≥0)
    (Ψ : BoundedContinuousFunction C(Set.Icc (0 : ℝ≥0) T, Euc d × ℝ) ℝ) (x : Euc d) :
    ∫ b, Ψ (pathClockOn ν T b) ∂(bm x) = ∫ b, Ψ (pairPath ν T b) ∂(bm x) := by
  refine integral_congr_ae ?_
  filter_upwards [PCAF.ae_clockExists hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hν x] with b hb
  rw [pathClockOn_eq_pairPath hb]

/-- **The coupled clocks** differ by at most `max(F_τ(B), F_τ(B̄))` (additivity on `Λ`, equal paths after `τ`). -/
theorem abs_clock_mirror_sub_le {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {m : Euc d} {ω : BrownianPath d}
    (hω : GMCTilings.ClockExists ν ω) (hM : GMCTilings.ClockExists ν (mirrorPath m ω))
    (hτ : couplingTime m ω ≠ ⊤) (s : ℝ≥0) :
    |(GMCTilings.clock ν (mirrorPath m ω) s : ℝ) - GMCTilings.clock ν ω s| ≤
      max (GMCTilings.clock ν ω (couplingTime m ω).toNNReal : ℝ)
        (GMCTilings.clock ν (mirrorPath m ω) (couplingTime m ω).toNNReal) := by
  set τ' := (couplingTime m ω).toNNReal with hτ'
  rcases le_total s τ' with hs | hs
  · have h1 : (GMCTilings.clock ν ω s : ℝ) ≤ GMCTilings.clock ν ω τ' := by exact_mod_cast hω.monotone hs
    have h2 : (GMCTilings.clock ν (mirrorPath m ω) s : ℝ) ≤ GMCTilings.clock ν (mirrorPath m ω) τ' := by
      exact_mod_cast hM.monotone hs
    have h3 : (0 : ℝ) ≤ GMCTilings.clock ν ω s := (GMCTilings.clock ν ω s).coe_nonneg
    have h4 : (0 : ℝ) ≤ GMCTilings.clock ν (mirrorPath m ω) s := NNReal.coe_nonneg _
    rw [abs_sub_le_iff]
    constructor
    · linarith [le_max_right (GMCTilings.clock ν ω τ' : ℝ) (GMCTilings.clock ν (mirrorPath m ω) τ')]
    · linarith [le_max_left (GMCTilings.clock ν ω τ' : ℝ) (GMCTilings.clock ν (mirrorPath m ω) τ')]
  · have hshift : shiftPath τ' (mirrorPath m ω) = shiftPath τ' ω := by
      ext1 u
      change mirrorPath m ω (τ' + u) = ω (τ' + u)
      refine mirrorPath_apply_of_le m ?_
      rw [← ENNReal.coe_toNNReal hτ]
      exact_mod_cast le_self_add
    have hsplit : s = τ' + (s - τ') := (add_tsub_cancel_of_le hs).symm
    have e1 := hω.clock_add τ' (s - τ')
    have e2 := hM.clock_add τ' (s - τ')
    rw [← hsplit] at e1 e2
    rw [hshift] at e2
    rw [e1, e2]
    push_cast
    rw [show (GMCTilings.clock ν (mirrorPath m ω) τ' : ℝ) + GMCTilings.clock ν (shiftPath τ' ω) (s - τ') -
      (GMCTilings.clock ν ω τ' + GMCTilings.clock ν (shiftPath τ' ω) (s - τ')) =
      GMCTilings.clock ν (mirrorPath m ω) τ' - GMCTilings.clock ν ω τ' by ring]
    rw [abs_sub_le_iff]
    constructor
    · linarith [le_max_right (GMCTilings.clock ν ω τ' : ℝ) (GMCTilings.clock ν (mirrorPath m ω) τ'),
        (GMCTilings.clock ν ω τ').coe_nonneg]
    · linarith [le_max_left (GMCTilings.clock ν ω τ' : ℝ) (GMCTilings.clock ν (mirrorPath m ω) τ'),
        (GMCTilings.clock ν (mirrorPath m ω) τ').coe_nonneg]

/-- LBM-COUPLE's `tendstoInMeasure_coupledClock` for every `ν ∈ 𝒦_pb` (only `Λ` is used, not `Λ*`). -/
theorem tendstoInMeasure_coupledClock_kato (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsKatoPB ν) {x₀ : Euc d}
    {y : ℕ → Euc d} (hy : Tendsto y atTop (𝓝 x₀)) :
    TendstoInMeasure (bm x₀) (fun n => coupledClock ν x₀ (y n)) atTop (fun _ => 0) := by
  have := hν.1
  rw [tendstoInMeasure_iff_dist]
  intro r hr
  refine ENNReal.tendsto_atTop_zero.mpr fun η hη => ?_
  rcases eq_or_ne η ⊤ with hηtop | hηtop
  · exact ⟨0, fun n _ => by rw [hηtop]; exact le_top⟩
  set e : ℝ≥0∞ := η / 3 with hedef
  have he : 0 < e := ENNReal.div_pos hη.ne' (by norm_num)
  have heq : 0 < e * ENNReal.ofReal (min r 1) :=
    ENNReal.mul_pos he.ne' (ENNReal.ofReal_pos.mpr (lt_min hr one_pos)).ne'
  set R₀ : ℝ := ‖x₀‖ + 1
  obtain ⟨δ, hδ, hsmall⟩ := exists_lintegral_min_pcafClock_le hd hν (R := R₀) (by positivity) heq
  have hmk : ∀ z ∈ closedBall (0 : Euc d) R₀, bm z {ω | r ≤ (pcafClock ν ω δ).toReal} ≤ e :=
    fun z hz => bm_le_pcafClock_toReal z δ hr (hsmall δ le_rfl z hz)
  obtain ⟨ρ₀, hρ₀, hcoup⟩ := exists_couplingTime_le (d := d) hδ he
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hy) (min ρ₀ 1) (lt_min hρ₀ one_pos))
  refine ⟨N, fun n hn => ?_⟩
  set m : Euc d := (1 / 2 : ℝ) • (x₀ + y n) with hm
  obtain ⟨hMm, hlaw, -, -, -⟩ := coupling_mirror x₀ (y n)
  rw [← hm] at hMm hlaw
  have hyn : dist (y n) x₀ < min ρ₀ 1 := hN n hn
  have hx₀K : x₀ ∈ closedBall (0 : Euc d) R₀ := by rw [mem_closedBall, dist_zero_right]; linarith
  have hynK : y n ∈ closedBall (0 : Euc d) R₀ := by
    rw [mem_closedBall, dist_zero_right]
    have h1 : ‖y n - x₀‖ < 1 := by rw [← dist_eq_norm]; exact hyn.trans_le (min_le_right _ _)
    linarith [norm_le_norm_add_norm_sub' (y n) x₀]
  set A : Set (BrownianPath d) := {ω | r ≤ (pcafClock ν ω δ).toReal} with hA
  have hAm : MeasurableSet A :=
    measurableSet_le measurable_const (ENNReal.measurable_toReal.comp (PCAF.measurable_pcafClock δ))
  have hpre : bm x₀ (mirrorPath m ⁻¹' A) ≤ e := by
    rw [← Measure.map_apply hMm hAm, hlaw]; exact hmk (y n) hynK
  have hτ : bm x₀ {ω | (δ : ℝ≥0∞) < couplingTime m ω} ≤ e :=
    hcoup x₀ (y n) (by rw [dist_comm]; exact hyn.trans_le (min_le_left _ _))
  have hgood1 := PCAF.ae_clockExists hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hν x₀
  have hgood2 : ∀ᵐ ω ∂(bm x₀), GMCTilings.ClockExists ν (mirrorPath m ω) := by
    have h := PCAF.ae_clockExists hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hν (y n)
    rw [← hlaw] at h
    exact ae_of_ae_map hMm.aemeasurable h
  have hsub : {ω | r ≤ dist (coupledClock ν x₀ (y n) ω) 0} ≤ᵐ[bm x₀]
      (({ω | (δ : ℝ≥0∞) < couplingTime m ω} ∪ A) ∪ mirrorPath m ⁻¹' A : Set (BrownianPath d)) := by
    filter_upwards [hgood1, hgood2] with ω h1 h2 hω
    change r ≤ dist (coupledClock ν x₀ (y n) ω) 0 at hω
    by_cases hτω : (δ : ℝ≥0∞) < couplingTime m ω
    · exact Or.inl (Or.inl hτω)
    · have hle : (couplingTime m ω).toNNReal ≤ δ :=
        (ENNReal.toNNReal_mono ENNReal.coe_ne_top (not_lt.mp hτω)).trans_eq (ENNReal.toNNReal_coe δ)
      have hf1 : pcafClock ν ω δ ≠ ⊤ := PCAF.ClockExists.pcafClock_ne_top h1 δ
      have hf2 : pcafClock ν (mirrorPath m ω) δ ≠ ⊤ := PCAF.ClockExists.pcafClock_ne_top h2 δ
      have m1 := ENNReal.toReal_mono hf1 (PCAF.monotone_pcafClock ω hle)
      have m2 := ENNReal.toReal_mono hf2 (PCAF.monotone_pcafClock (mirrorPath m ω) hle)
      unfold coupledClock at hω
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_of_le_left ENNReal.toReal_nonneg)] at hω
      rcases le_max_iff.mp hω with h | h
      · exact Or.inl (Or.inr (h.trans m1))
      · exact Or.inr (h.trans m2)
  calc bm x₀ {ω | r ≤ dist (coupledClock ν x₀ (y n) ω) 0}
      ≤ bm x₀ (({ω | (δ : ℝ≥0∞) < couplingTime m ω} ∪ A) ∪ mirrorPath m ⁻¹' A) := measure_mono_ae hsub
    _ ≤ bm x₀ {ω | (δ : ℝ≥0∞) < couplingTime m ω} + bm x₀ A + bm x₀ (mirrorPath m ⁻¹' A) :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ e + e + e := add_le_add (add_le_add hτ (hmk x₀ hx₀K)) hpre
    _ = η := ENNReal.add_thirds η


/-- The coupling time tends to `0` in `P_{x₀}`-probability as `y_n → x₀` (Lemma 5.13). -/
theorem tendstoInMeasure_couplingTime {x₀ : Euc d} {y : ℕ → Euc d} (hy : Tendsto y atTop (𝓝 x₀)) :
    TendstoInMeasure (bm x₀) (fun n ω => (couplingTime ((1 / 2 : ℝ) • (x₀ + y n)) ω).toReal) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_dist]
  intro r hr
  refine ENNReal.tendsto_atTop_zero.mpr fun η hη => ?_
  have hr2 : (0 : ℝ≥0) < (r / 2).toNNReal := Real.toNNReal_pos.2 (by linarith)
  obtain ⟨ρ, hρ, hcoup⟩ := exists_couplingTime_le (d := d) hr2 hη
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hy) ρ hρ)
  refine ⟨N, fun n hn => (measure_mono fun ω hω => ?_).trans (hcoup x₀ (y n) (by rw [dist_comm]; exact hN n hn))⟩
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hω ⊢
  have hne : couplingTime ((1 / 2 : ℝ) • (x₀ + y n)) ω ≠ ⊤ := by
    intro h; rw [h, ENNReal.toReal_top] at hω; linarith
  show ENNReal.ofReal (r / 2) < couplingTime ((1 / 2 : ℝ) • (x₀ + y n)) ω
  rw [← ENNReal.ofReal_toReal hne]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)

/-- A common subsequence along which both the coupled clocks and the coupling times tend to `0`, `P_{x₀}`-a.s. -/
theorem exists_subseq_ae_coupled (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsKatoPB ν) {x₀ : Euc d}
    {y : ℕ → Euc d} (hy : Tendsto y atTop (𝓝 x₀)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂(bm x₀),
      Tendsto (fun k => coupledClock ν x₀ (y (ns k)) ω) atTop (𝓝 0) ∧
      Tendsto (fun k => (couplingTime ((1 / 2 : ℝ) • (x₀ + y (ns k))) ω).toReal) atTop (𝓝 0) := by
  have h1 := tendstoInMeasure_coupledClock_kato hd hν hy
  have h2 := tendstoInMeasure_couplingTime (d := d) hy
  have hc0 : ∀ n ω, 0 ≤ coupledClock ν x₀ (y n) ω := fun n ω => le_max_of_le_left ENNReal.toReal_nonneg
  set Z : ℕ → BrownianPath d → ℝ := fun n ω =>
    coupledClock ν x₀ (y n) ω + (couplingTime ((1 / 2 : ℝ) • (x₀ + y n)) ω).toReal with hZdef
  have hZ : TendstoInMeasure (bm x₀) Z atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_dist] at h1 h2 ⊢
    intro r hr
    have hsub : ∀ n, {ω | r ≤ dist (Z n ω) 0} ⊆ {ω | r / 2 ≤ dist (coupledClock ν x₀ (y n) ω) 0} ∪
        {ω | r / 2 ≤ dist ((couplingTime ((1 / 2 : ℝ) • (x₀ + y n)) ω).toReal) 0} := by
      intro n ω hω
      simp only [Set.mem_ofPred_eq, mem_union, Real.dist_eq, sub_zero, hZdef] at hω ⊢
      rw [abs_of_nonneg (add_nonneg (hc0 n ω) ENNReal.toReal_nonneg)] at hω
      rw [abs_of_nonneg (hc0 n ω), abs_of_nonneg ENNReal.toReal_nonneg]
      by_contra hc
      push_neg at hc
      linarith [hc.1, hc.2]
    have hsum := (h1 (r / 2) (by linarith)).add (h2 (r / 2) (by linarith))
    rw [add_zero] at hsum
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
      fun n => (measure_mono (hsub n)).trans (measure_union_le _ _)
  obtain ⟨ns, hns, hae⟩ := hZ.exists_seq_tendsto_ae
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hae] with ω hω
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hω (fun k => hc0 _ ω)
      (fun k => le_add_of_nonneg_right ENNReal.toReal_nonneg),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hω (fun k => ENNReal.toReal_nonneg)
      (fun k => le_add_of_nonneg_left (hc0 _ ω))⟩

/-- **The pointwise estimate**: the coupled pair paths are uniformly close on `[0, T]`. -/
theorem dist_pairPath_mirror_le {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] (T : ℝ≥0) {x₀ y : Euc d}
    {ω : BrownianPath d} (hω : GMCTilings.ClockExists ν ω)
    (hM : GMCTilings.ClockExists ν (mirrorPath ((1 / 2 : ℝ) • (x₀ + y)) ω))
    (hτ : couplingTime ((1 / 2 : ℝ) • (x₀ + y)) ω ≠ ⊤) (s : Set.Icc (0 : ℝ≥0) T) :
    dist (pairPath ν T (mirrorPath ((1 / 2 : ℝ) • (x₀ + y)) ω) s) (pairPath ν T ω s) ≤
      max (if couplingTime ((1 / 2 : ℝ) • (x₀ + y)) ω ≤ ((s : ℝ≥0) : ℝ≥0∞) then 0
        else 2 * dist (ω s) x₀ + 2 * dist x₀ y) (coupledClock ν x₀ y ω) := by
  set m : Euc d := (1 / 2 : ℝ) • (x₀ + y) with hm
  rw [Prod.dist_eq]
  refine max_le_max ?_ ?_
  · show dist (mirrorPath m ω s) (ω s) ≤ _
    split_ifs with hs
    · rw [mirrorPath_apply_of_le m hs, dist_self]
    · have h1 := dist_mirrorPath_le m x₀ ω s
      rw [hm, two_smul_midpoint_sub] at h1
      calc dist (mirrorPath m ω s) (ω s) ≤ dist (mirrorPath m ω s) y + dist y x₀ + dist x₀ (ω s) :=
            dist_triangle4 _ _ _ _
        _ ≤ (dist (ω s) x₀ + dist x₀ y) + dist y x₀ + dist x₀ (ω s) := by gcongr
        _ = 2 * dist (ω s) x₀ + 2 * dist x₀ y := by rw [dist_comm y x₀, dist_comm x₀ (ω s)]; ring
  · show dist (GMCTilings.clock ν (mirrorPath m ω) s : ℝ) (GMCTilings.clock ν ω s : ℝ) ≤ _
    rw [Real.dist_eq]
    refine (abs_clock_mirror_sub_le hω hM hτ s).trans (le_of_eq ?_)
    unfold coupledClock
    rw [← PCAF.coe_clock_eq_pcafClock hω, ← PCAF.coe_clock_eq_pcafClock hM]
    rfl

/-- **Theorem 5.12 (B5)** for every `ν ∈ 𝒦_pb`: `x ↦ E_x Ψ((B_s, F_s)_{s ≤ T})` is continuous. -/
theorem clockStartContInput (hd : 2 ≤ d) : ClockStartContInput d := by
  intro ν hν T _ Ψ
  have := hν.1
  have e : (fun x => ∫ b, Ψ (pathClockOn ν T b) ∂(bm x)) = fun x => ∫ b, Ψ (pairPath ν T b) ∂(bm x) :=
    funext fun x => integral_pathClockOn_eq hd hν T Ψ x
  rw [e, continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, tendsto_nhds_iff_seq_tendsto]
  intro y hy
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  have hyφ : Tendsto (fun n => y (φ n)) atTop (𝓝 x₀) := hy.comp hφ
  obtain ⟨ns, hns, hae⟩ := exists_subseq_ae_coupled hd hν hyφ
  have hyns : Tendsto (fun k => y (φ (ns k))) atTop (𝓝 x₀) := hyφ.comp hns.tendsto_atTop
  refine ⟨ns, ?_⟩
  have hmeasΨ : Measurable fun b => Ψ (pairPath ν T b) := Ψ.continuous.measurable.comp (measurable_pairPath T)
  have htr : ∀ k, ∫ b, Ψ (pairPath ν T b) ∂(bm (y (φ (ns k)))) =
      ∫ ω, Ψ (pairPath ν T (mirrorPath ((1 / 2 : ℝ) • (x₀ + y (φ (ns k)))) ω)) ∂(bm x₀) := by
    intro k
    obtain ⟨hMm, hlaw, -, -, -⟩ := coupling_mirror x₀ (y (φ (ns k)))
    rw [← hlaw, integral_map hMm.aemeasurable hmeasΨ.aestronglyMeasurable]
  simp only [Function.comp_apply]
  simp_rw [htr]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖Ψ‖)
    (fun k => (hmeasΨ.comp (measurable_mirrorPath _)).aestronglyMeasurable) (integrable_const _)
    (fun k => Eventually.of_forall fun ω => Ψ.norm_coe_le_norm _) ?_
  have hcl0 := PCAF.ae_clockExists hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hν x₀
  have hclk : ∀ k, ∀ᵐ ω ∂(bm x₀), GMCTilings.ClockExists ν (mirrorPath ((1 / 2 : ℝ) • (x₀ + y (φ (ns k)))) ω) := by
    intro k
    obtain ⟨hMm, hlaw, -, -, -⟩ := coupling_mirror x₀ (y (φ (ns k)))
    have h := PCAF.ae_clockExists hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hν (y (φ (ns k)))
    rw [← hlaw] at h
    exact ae_of_ae_map hMm.aemeasurable h
  have hτk : ∀ k, ∀ᵐ ω ∂(bm x₀), couplingTime ((1 / 2 : ℝ) • (x₀ + y (φ (ns k)))) ω ≠ ⊤ := by
    intro k
    obtain ⟨-, -, -, -, hnull⟩ := coupling_mirror x₀ (y (φ (ns k)))
    exact measure_eq_zero_iff_ae_notMem.1 hnull
  filter_upwards [hae, hcl0, ae_all_iff.2 hclk, ae_all_iff.2 hτk, ae_bm_eval_zero x₀] with ω hω hω0 hM hfin h0
  obtain ⟨hcc, hτ⟩ := hω
  refine (Ψ.continuous.tendsto _).comp ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨η, hη, hηω⟩ := Metric.continuousAt_iff.1 (ω.continuous.continuousAt (x := 0)) (ε / 8) (by positivity)
  have hdist : ∀ᶠ k in atTop, dist x₀ (y (φ (ns k))) < ε / 8 := by
    have := (tendsto_iff_dist_tendsto_zero.1 hyns).eventually (gt_mem_nhds (show (0 : ℝ) < ε / 8 by positivity))
    filter_upwards [this] with k hk
    rwa [dist_comm]
  obtain ⟨K, hK⟩ := eventually_atTop.1 (((hτ.eventually (gt_mem_nhds hη)).and
    (hcc.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity)))).and hdist)
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hK k hk
  have hle : dist (pairPath ν T (mirrorPath ((1 / 2 : ℝ) • (x₀ + y (φ (ns k)))) ω)) (pairPath ν T ω) ≤ ε / 2 := by
    refine (ContinuousMap.dist_le (by positivity)).2 fun s => ?_
    refine (dist_pairPath_mirror_le T hω0 (hM k) (hfin k) s).trans (max_le ?_ h2.le)
    split_ifs with hs
    · positivity
    · push_neg at hs
      have h4 := ENNReal.toReal_strict_mono (hfin k) hs
      rw [ENNReal.coe_toReal] at h4
      have hs' : dist ((s : ℝ≥0)) 0 < η := by
        rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (s : ℝ≥0).coe_nonneg]
        linarith
      have hd0 : dist (ω s) x₀ < ε / 8 := by
        have := hηω hs'
        rwa [h0] at this
      linarith
  exact lt_of_le_of_lt hle (half_lt_self hε)

end LBMHigherDim
