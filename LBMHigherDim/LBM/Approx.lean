import LBMHigherDim.LBM.UniformKato
import GMCTilings.Clock.JointMeasurable

/-!
# Theorem 5.12 (B2): approximation of the clock by continuous densities (deterministic in the measure)

For `ν ∈ 𝒦_pb` and continuous densities `ϱ_k ≥ 0` with `ϱ_k dy → ν` vaguely and uniform Kato control:
`sup_{x ∈ B(0,R)} E_x sup_{t ≤ τ_R} |∫₀ᵗ ϱ_k(B_s) ds − F_t|² → 0` (`tendsto_lintegral_clockGap_exitBall`), and the gap on
`[0, T]` tends to `0` in `P_x`-probability from every start (`tendsto_bm_clockGap`). This is target (a3) for a fixed
measure (`approx_of_isKatoPB`). Proof: Theorem L2.10(f′) identifies `∫₀ᵗ ϱ_k(B_s) ds` with the clock of `ϱ_k dy`
(LBM-PCAF `kato_density`), Theorem L2.10(e) (`kato_stability`) gives the first claim; the second follows by Chebyshev
on the rational supremum (measurable) and `P_x(τ_R ≤ T) → 0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- `(⨆ i, f i)² = ⨆ i, f i²` in `ℝ≥0∞`. -/
theorem iSup_sq_eq {ι : Sort*} (f : ι → ℝ≥0∞) : (⨆ i, f i) ^ 2 = ⨆ i, f i ^ 2 :=
  Monotone.map_iSup_of_continuousAt (f := fun x : ℝ≥0∞ => x ^ 2) (ENNReal.continuous_pow 2).continuousAt
    (fun a b h => by simp only; gcongr) (by simp)

/-- A continuous `f : ℝ≥0 → ℝ≥0∞` has the same supremum over rational times. -/
theorem iSup_eq_iSup_rat_of_continuous {f : ℝ≥0 → ℝ≥0∞} (hf : Continuous f) :
    ⨆ t, f t = ⨆ q : ℚ, f (q : ℝ).toNNReal := by
  refine le_antisymm (iSup_le fun t => ?_) (iSup_le fun q => le_iSup _ _)
  obtain ⟨n, hn⟩ := exists_nat_ge t
  obtain ⟨q, -, hq⟩ := GMCTilings.exists_seq_rat_tendsto (n := n) hn
  exact le_of_tendsto' ((hf.tendsto t).comp hq) fun i => le_iSup (fun q : ℚ => f (q : ℝ).toNNReal) (q i)

/-- The squared gap of two clocks stopped at `τ_R` at time `t` (the integrand of `kato_stability`). -/
noncomputable def gapTerm (ν ν' : Measure (Euc d)) (R : ℝ) (b : BrownianPath d) (t : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal (((pcafClock ν' b (stopTimeAt R t b)).toReal - (pcafClock ν b (stopTimeAt R t b)).toReal) ^ 2)

/-- Its supremum over rational times (a measurable function of the path). -/
noncomputable def gapQ (ν ν' : Measure (Euc d)) (R : ℝ) (b : BrownianPath d) : ℝ≥0∞ :=
  ⨆ q : ℚ, gapTerm ν ν' R b (q : ℝ).toNNReal

theorem measurable_gapQ {ν ν' : Measure (Euc d)} [IsLocallyFiniteMeasure ν] [IsLocallyFiniteMeasure ν'] (R : ℝ) :
    Measurable (gapQ ν ν' R) := by
  refine Measurable.iSup fun q => ?_
  have h1 : ∀ μ : Measure (Euc d), IsLocallyFiniteMeasure μ →
      Measurable fun b : BrownianPath d => pcafClock μ b (stopTimeAt R (q : ℝ).toNNReal b) := by
    intro μ _
    exact Measurable.comp (g := fun p : ℝ≥0 × BrownianPath d => pcafClock μ p.2 p.1)
      (f := fun b => (stopTimeAt R (q : ℝ).toNNReal b, b)) PCAF.measurable_pcafClock_uncurry
      ((PCAF.measurable_stopTimeAt R _).prodMk measurable_id)
  unfold gapTerm
  exact ((((h1 ν' inferInstance).ennreal_toReal).sub (h1 ν inferInstance).ennreal_toReal).pow_const 2).ennreal_ofReal

/-- On paths where both clocks are continuous and finite, the gap is continuous in time. -/
theorem continuous_gapTerm {ν ν' : Measure (Euc d)} (R : ℝ) {b : BrownianPath d}
    (hc : Continuous (pcafClock ν b)) (hf : ∀ t, pcafClock ν b t ≠ ⊤)
    (hc' : Continuous (pcafClock ν' b)) (hf' : ∀ t, pcafClock ν' b t ≠ ⊤) : Continuous (gapTerm ν ν' R b) := by
  have hs : Continuous fun t => stopTimeAt R t b := by
    have : (fun t => stopTimeAt R t b) = fun t => ParameterizedWalk.stopTimeAt (exitBall R) t b :=
      funext fun t => PCAF.stopTimeAt_eq_pw R t b
    rw [this]; exact ParameterizedWalk.continuous_stopTimeAt _ b
  have hr : ∀ μ : Measure (Euc d), Continuous (pcafClock μ b) → (∀ t, pcafClock μ b t ≠ ⊤) →
      Continuous fun t => (pcafClock μ b (stopTimeAt R t b)).toReal := by
    intro μ hcμ hfμ
    refine continuous_iff_continuousAt.2 fun t => ?_
    exact (ENNReal.continuousAt_toReal (hfμ (stopTimeAt R t b))).comp (f := fun t => pcafClock μ b (stopTimeAt R t b))
      (hcμ.comp hs).continuousAt
  unfold gapTerm
  exact ENNReal.continuous_ofReal.comp (((hr ν' hc' hf').sub (hr ν hc hf)).pow 2)

theorem gapQ_eq {ν ν' : Measure (Euc d)} (R : ℝ) {b : BrownianPath d}
    (hc : Continuous (pcafClock ν b)) (hf : ∀ t, pcafClock ν b t ≠ ⊤)
    (hc' : Continuous (pcafClock ν' b)) (hf' : ∀ t, pcafClock ν' b t ≠ ⊤) :
    gapQ ν ν' R b = ⨆ t, gapTerm ν ν' R b t :=
  (iSup_eq_iSup_rat_of_continuous (continuous_gapTerm R hc hf hc' hf')).symm

/-- The time integral of a continuous density along a path, as the real part of its lintegral. -/
theorem intervalIntegral_eq_toReal_lintegral {ϱ : Euc d → ℝ} (hϱ : Continuous ϱ) (hpos : ∀ y, 0 ≤ ϱ y)
    (b : BrownianPath d) (t : ℝ≥0) :
    ∫ s in (0 : ℝ)..(t : ℝ), ϱ (b s.toNNReal) = (∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (ϱ (b s.toNNReal))).toReal := by
  rw [intervalIntegral.integral_of_le t.coe_nonneg]
  exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun s => hpos _)
    (hϱ.comp (b.continuous.comp continuous_real_toNNReal)).aestronglyMeasurable

/-- **Pointwise bound**: where the density formula (L2.10(f′)) holds, the squared gap up to `τ_R` is at most the
stopped gap of the two clocks. -/
theorem clockGap_exitBall_sq_le {ν : Measure (Euc d)} {ϱ : Euc d → ℝ} (hϱ : Continuous ϱ) (hpos : ∀ y, 0 ≤ ϱ y)
    (R : ℝ) {b : BrownianPath d}
    (hb : ∀ t : ℝ≥0, (∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (ϱ (b s.toNNReal))) ≠ ⊤ ∧
      pcafClock (volume.withDensity fun y => ENNReal.ofReal (ϱ y)) b t =
        ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (ϱ (b s.toNNReal))) :
    clockGap ϱ (pcafClock ν) (exitBall R b) b ^ 2 ≤
      ⨆ t, gapTerm ν (volume.withDensity fun y => ENNReal.ofReal (ϱ y)) R b t := by
  unfold clockGap
  rw [iSup_sq_eq]
  refine iSup_le fun t => ?_
  rw [iSup_sq_eq]
  refine iSup_le fun ht => ?_
  refine le_trans (le_of_eq ?_) (le_iSup _ t)
  unfold gapTerm
  rw [PCAF.stopTimeAt_of_ge ht, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, (hb t).2,
    intervalIntegral_eq_toReal_lintegral hϱ hpos]

/-- **(B2), first claim**: `sup_{x ∈ B(0,R)} E_x sup_{t ≤ τ_R} |∫₀ᵗ ϱ_k(B_s) ds − F_t|² → 0`. -/
theorem tendsto_lintegral_clockGap_exitBall (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsKatoPB ν)
    {ϱs : ℕ → Euc d → ℝ} (hc : ∀ k, Continuous (ϱs k)) (hpos : ∀ k y, 0 ≤ ϱs k y)
    (hv : IsVagueLimitSeq (fun k => volume.withDensity fun y => ENNReal.ofReal (ϱs k y)) ν)
    (hu : HasUniformKato (fun k => volume.withDensity fun y => ENNReal.ofReal (ϱs k y))) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun k => ⨆ x ∈ ball (0 : Euc d) R,
      ∫⁻ b, clockGap (ϱs k) (pcafClock ν) (exitBall R b) b ^ 2 ∂(bm x)) atTop (𝓝 0) := by
  have hνs : ∀ k, IsKatoPB (volume.withDensity fun y => ENNReal.ofReal (ϱs k y)) := fun k =>
    isKatoPB_withDensity_of_continuous hd (hc k)
  have hst := kato_stability hd hνs hν hv hu hR
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hst (fun _ => bot_le) fun k => ?_
  refine iSup₂_mono fun x _ => lintegral_mono_ae ?_
  filter_upwards [kato_density hd (ϱ := fun y => ENNReal.ofReal (ϱs k y))
    ((hc k).measurable.ennreal_ofReal) (hνs k) x] with b hb
  exact clockGap_exitBall_sq_le (hc k) (hpos k) R hb

/-- `R ↦ τ_R` is monotone. -/
theorem exitBall_mono {R R' : ℝ} (h : R ≤ R') (b : BrownianPath d) : exitBall R b ≤ exitBall R' b :=
  PCAF.le_exitBall_of_forall fun s hs => ball_subset_ball h (PCAF.mem_ball_of_lt_exitBall hs)

/-- `T < τ_R` once `R` exceeds the maximum of `|B|` on `[0, T + 1]`. -/
theorem exists_lt_exitBall (b : BrownianPath d) (T : ℝ≥0) : ∃ M : ℝ, ∀ R, M < R → (T : ℝ≥0∞) < exitBall R b := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T + 1)).exists_bound_of_continuousOn
    (b.continuous.continuousOn (s := Icc 0 (T + 1)))
  refine ⟨M, fun R hR => ?_⟩
  have hle : ((T + 1 : ℝ≥0) : ℝ≥0∞) ≤ exitBall R b := by
    refine PCAF.le_exitBall_of_forall fun s hs => ?_
    have hs' : s ∈ Icc (0 : ℝ≥0) (T + 1) := ⟨zero_le, by exact_mod_cast hs.le⟩
    rw [mem_ball, dist_zero_right]
    exact (hM s hs').trans_lt hR
  refine lt_of_lt_of_le ?_ hle
  exact_mod_cast (lt_add_one T)

/-- `P_x(τ_R ≤ T) → 0` as `R → ∞`. -/
theorem tendsto_bm_exitBall_le (x : Euc d) (T : ℝ≥0) :
    Tendsto (fun n : ℕ => bm x {b | exitBall ((n : ℝ)) b ≤ T}) atTop (𝓝 0) := by
  have hanti : Antitone fun n : ℕ => {b : BrownianPath d | exitBall ((n : ℝ)) b ≤ T} := by
    intro m n hmn b hb
    exact (exitBall_mono (by exact_mod_cast hmn) b).trans hb
  have hinter : (⋂ n : ℕ, {b : BrownianPath d | exitBall ((n : ℝ)) b ≤ T}) = ∅ := by
    ext b
    simp only [mem_iInter, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_le]
    obtain ⟨M, hM⟩ := exists_lt_exitBall b T
    obtain ⟨n, hn⟩ := exists_nat_gt M
    exact ⟨n, hM _ hn⟩
  have := tendsto_measure_iInter_atTop (μ := bm x)
    (fun n => (measurableSet_le (PCAF.measurable_exitBall _) measurable_const).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rwa [hinter, measure_empty] at this

/-- **(B2), second claim**: the gap on `[0, T]` tends to `0` in `P_x`-probability, for every start `x`. -/
theorem tendsto_bm_clockGap (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsKatoPB ν)
    {ϱs : ℕ → Euc d → ℝ} (hc : ∀ k, Continuous (ϱs k)) (hpos : ∀ k y, 0 ≤ ϱs k y)
    (hv : IsVagueLimitSeq (fun k => volume.withDensity fun y => ENNReal.ofReal (ϱs k y)) ν)
    (hu : HasUniformKato (fun k => volume.withDensity fun y => ENNReal.ofReal (ϱs k y)))
    (x : Euc d) (T : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun k => bm x {b | ENNReal.ofReal η ≤ clockGap (ϱs k) (pcafClock ν) T b}) atTop (𝓝 0) := by
  set νs : ℕ → Measure (Euc d) := fun k => volume.withDensity fun y => ENNReal.ofReal (ϱs k y) with hνsdef
  have hνs : ∀ k, IsKatoPB (νs k) := fun k => isKatoPB_withDensity_of_continuous hd (hc k)
  have := hν.1
  have hlf : ∀ k, IsLocallyFiniteMeasure (νs k) := fun k => (hνs k).1
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hev1 : ∀ᶠ n : ℕ in atTop, bm x {b | exitBall ((n : ℝ)) b ≤ T} ≤ ε / 2 :=
    (tendsto_bm_exitBall_le x T).eventually (eventually_le_nhds hε2)
  have hev2 : ∀ᶠ n : ℕ in atTop, ‖x‖ < (n : ℝ) := tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖x‖
  obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
  set R : ℝ := (n : ℝ) with hRdef
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg x) hn2
  have hx : x ∈ ball (0 : Euc d) R := by rw [mem_ball, dist_zero_right]; exact hn2
  have hst := kato_stability hd hνs hν hv hu hR
  set c : ℝ≥0∞ := ENNReal.ofReal (η ^ 2) with hcdef
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 (pow_pos hη 2)).ne'
  have hcpos : 0 < ε / 2 * c := ENNReal.mul_pos hε2.ne' hc0
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hst.eventually (eventually_le_nhds hcpos))
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨Λ, -, hΛ, -, hΛp⟩ := (kato_isStrictPCAF hd hν).1.defining
  obtain ⟨Λk, -, hΛk, -, hΛkp⟩ := (kato_isStrictPCAF hd (hνs k)).1.defining
  have hΛae : ∀ᵐ b ∂(bm x), b ∈ Λ := ae_iff.2 (hΛ x)
  have hΛkae : ∀ᵐ b ∂(bm x), b ∈ Λk := ae_iff.2 (hΛk x)
  have hdens := kato_density hd (ϱ := fun y => ENNReal.ofReal (ϱs k y)) ((hc k).measurable.ennreal_ofReal) (hνs k) x
  have hsub : {b | ENNReal.ofReal η ≤ clockGap (ϱs k) (pcafClock ν) T b} ≤ᵐ[bm x]
      ({b | exitBall R b ≤ T} ∪ {b | c ≤ gapQ ν (νs k) R b} : Set (BrownianPath d)) := by
    filter_upwards [hΛae, hΛkae, hdens] with b hb hbk hbd
    intro hgap
    by_cases hT : exitBall R b ≤ T
    · exact Or.inl hT
    right
    push_neg at hT
    have hmono : clockGap (ϱs k) (pcafClock ν) T b ≤ clockGap (ϱs k) (pcafClock ν) (exitBall R b) b :=
      iSup_mono fun t => iSup_mono' fun ht => ⟨ht.trans hT.le, le_rfl⟩
    have h1 := clockGap_exitBall_sq_le (ν := ν) (hc k) (hpos k) R hbd
    rw [← gapQ_eq R (hΛp b hb).2.2.1 (hΛp b hb).2.2.2.1 (hΛkp b hbk).2.2.1 (hΛkp b hbk).2.2.2.1] at h1
    show c ≤ gapQ ν (νs k) R b
    calc c = ENNReal.ofReal η ^ 2 := ENNReal.ofReal_pow hη.le 2
      _ ≤ clockGap (ϱs k) (pcafClock ν) T b ^ 2 := by gcongr
      _ ≤ clockGap (ϱs k) (pcafClock ν) (exitBall R b) b ^ 2 := by gcongr
      _ ≤ gapQ ν (νs k) R b := h1
  have hmarkov : bm x {b | c ≤ gapQ ν (νs k) R b} ≤ ε / 2 := by
    calc bm x {b | c ≤ gapQ ν (νs k) R b} ≤ (∫⁻ b, gapQ ν (νs k) R b ∂(bm x)) / c :=
          meas_ge_le_lintegral_div (measurable_gapQ R).aemeasurable hc0 ENNReal.ofReal_ne_top
      _ ≤ (ε / 2 * c) / c := by
          gcongr
          calc ∫⁻ b, gapQ ν (νs k) R b ∂(bm x) ≤ ∫⁻ b, (⨆ t, gapTerm ν (νs k) R b t) ∂(bm x) :=
                lintegral_mono fun b => iSup_le fun q => le_iSup (gapTerm ν (νs k) R b) _
            _ ≤ ⨆ x' ∈ ball (0 : Euc d) R, ∫⁻ b, (⨆ t, gapTerm ν (νs k) R b t) ∂(bm x') :=
                le_iSup₂ (f := fun x' _ => ∫⁻ b, (⨆ t, gapTerm ν (νs k) R b t) ∂(bm x')) x hx
            _ ≤ ε / 2 * c := hN k hk
      _ = ε / 2 := ENNReal.mul_div_cancel_right hc0 ENNReal.ofReal_ne_top
  calc bm x {b | ENNReal.ofReal η ≤ clockGap (ϱs k) (pcafClock ν) T b}
      ≤ bm x ({b | exitBall R b ≤ T} ∪ {b | c ≤ gapQ ν (νs k) R b}) := measure_mono_ae hsub
    _ ≤ bm x {b | exitBall R b ≤ T} + bm x {b | c ≤ gapQ ν (νs k) R b} := measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hn1 hmarkov
    _ = ε := ENNReal.add_halves ε

/-- **Target (a3) for a fixed measure** (Theorem 5.12 (B2), deterministic): for `ν ∈ 𝒦_pb`, continuous densities
`ϱ_k ≥ 0` with `ϱ_k dy → ν` vaguely and uniform Kato control. -/
theorem approx_of_isKatoPB (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsKatoPB ν)
    (ϱs : ℕ → Euc d → ℝ) (hc : ∀ k, Continuous (ϱs k)) (hpos : ∀ k y, 0 ≤ ϱs k y)
    (hv : IsVagueLimitSeq (fun k => volume.withDensity fun y => ENNReal.ofReal (ϱs k y)) ν)
    (hu : HasUniformKato (fun k => volume.withDensity fun y => ENNReal.ofReal (ϱs k y))) :
    (∀ R : ℝ, 0 < R → Tendsto (fun k => ⨆ x ∈ Metric.ball (0 : Euc d) R,
        ∫⁻ b, clockGap (ϱs k) (pcafClock ν) (exitBall R b) b ^ 2 ∂(bm x)) atTop (𝓝 0)) ∧
    ∀ (x : Euc d) (T : ℝ≥0) (η : ℝ), 0 < η → Tendsto (fun k => bm x
        {b | ENNReal.ofReal η ≤ clockGap (ϱs k) (pcafClock ν) T b}) atTop (𝓝 0) :=
  ⟨fun _ hR => tendsto_lintegral_clockGap_exitBall hd hν hc hpos hv hu hR,
    fun x T _ hη => tendsto_bm_clockGap hd hν hc hpos hv hu x T hη⟩

end LBMHigherDim
