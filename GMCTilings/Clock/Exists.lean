import GMCTilings.Clock.Compare

/-!
# The whole-space clock (T5 Lemma 6.F) and its identification with PW's PCAF on bounded domains (bridge 3 of ruling G9)

For `ν` with the decay condition on every ball:

* `ae_clockExists`: for every start `x`, almost surely the dyadic limit exists locally uniformly in `t` (T5 Lemma 6.F(a));
* `ClockExists.*`: on those paths, the clock starts at `0`, is nondecreasing and continuous, it is additive with no further exceptional set, and the shifted
  path is again one of them (T5 Lemma 6.F(a), (c));
* `ae_measurePCAF_eq_pwClock'`: PW's `measurePCAF (2ν|_D) D` is the killed clock `pwClock ν D`, for every bounded open `D`, from every `x ∈ D`.

The factor: `B_s = W_{2s}` has generator `Δ`, and `∫_0^{2s} ν_ε(W_u) du = ∫_0^s (2ν_ε)(B_v) dv`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

attribute [local irreducible] mollTest

/-! ### Speed `1` and speed `2` -/

/-- The path `x + ω` of `W` from `x`. -/
abbrev pathFrom (x : Euc d) (ω : BrownianPath d) : BrownianPath d := ContinuousMap.const ℝ≥0 x + ω

@[simp] theorem pathFrom_apply (x : Euc d) (ω : BrownianPath d) (t : ℝ≥0) : pathFrom x ω t = x + ω t := rfl

theorem halfSpeed_apply (f : BrownianPath d) (t : ℝ≥0) : halfSpeed f t = f (t / 2) := rfl

theorem halfSpeed_startAt (x : Euc d) (ω : BrownianPath d) : halfSpeed (startAt x ω) = pathFrom x ω := by
  refine ContinuousMap.ext fun t => ?_
  rw [halfSpeed_apply, startAt_apply, pathFrom_apply]
  congr 2
  rw [mul_div_cancel₀ _ (two_ne_zero)]

theorem clockApprox_halfSpeed (ν : Measure (Euc d)) (ε : ℝ) (f : BrownianPath d) (s : ℝ≥0) :
    clockApprox ν ε (halfSpeed f) (2 * s) = 2 * timeIntegral (fun u => mollDens ν ε (f u)) s := by
  have e : ∀ u : ℝ, mollDens ν ε (halfSpeed f u.toNNReal) = mollDens ν ε (f (u / 2).toNNReal) := fun u => by
    rw [halfSpeed_apply, Real.toNNReal_div' (by norm_num)]
    simp
  simp only [clockApprox_eq_timeIntegral, timeIntegral]
  simp_rw [e]
  have := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := ((2 * s : ℝ≥0) : ℝ)) (fun v => mollDens ν ε (f v.toNNReal))
    (c := 2) (by norm_num)
  rw [this]
  simp

/-! ### The domains -/

section Domain

variable {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {δ : ℝ} {D : Set (Euc d)}

/-- `2ν|_D`, the measure of PW's theorem (ruling G9). -/
noncomputable abbrev twoRestrict (ν : Measure (Euc d)) (D : Set (Euc d)) : Measure (Euc d) := (2 : ℝ≥0∞) • ν.restrict D

omit [IsLocallyFiniteMeasure ν] in
theorem twoRestrict_compl (hD : IsOpen D) : twoRestrict ν D Dᶜ = 0 := by
  simp [twoRestrict, Measure.restrict_apply hD.measurableSet.compl]

theorem isFiniteMeasure_twoRestrict (hDb : Bornology.IsBounded D) : IsFiniteMeasure (twoRestrict ν D) := by
  haveI : IsFiniteMeasure (ν.restrict D) := ⟨by rw [Measure.restrict_apply_univ]; exact hDb.measure_lt_top⟩
  exact Measure.smul_finite _ (by norm_num)

omit [IsLocallyFiniteMeasure ν] in
theorem exists_decayCondition_twoRestrict (hν : IsLocallyDecaying δ ν) (hDb : Bornology.IsBounded D) :
    ∃ C, DecayCondition D (twoRestrict ν D) δ C := by
  obtain ⟨R, hR⟩ := hDb.subset_ball (0 : Euc d)
  obtain ⟨C, hδ0, hδ1, hC, hdec⟩ := hν R
  refine ⟨2 * C, hδ0, hδ1, by positivity, fun z hz r hr0 hr1 => ?_⟩
  have h1 : twoRestrict ν D (ball z r) ≤ 2 * ν (ball z r) := by
    simp only [twoRestrict, Measure.smul_apply, smul_eq_mul]
    gcongr
    exact Measure.restrict_le_self
  refine h1.trans ?_
  have h2 := hdec z (hR hz) r hr0 hr1
  calc 2 * ν (ball z r) ≤ 2 * ENNReal.ofReal (C * r ^ ((d : ℝ) - δ)) := by gcongr
    _ = _ := by
      rw [mul_assoc, ENNReal.ofReal_mul (p := 2) (by norm_num)]
      simp

/-- On the part of the path inside `D`, at small scales, the two approximations are one. -/
theorem mollPCAF_twoRestrict_eq {ε : ℝ} (hε : 0 < ε) (hD : IsOpen D) {f : BrownianPath d} {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) ≤ pathExitTime D f) (hball : ∀ u ≤ t, ball (f u) ε ⊆ D) :
    mollPCAF (twoRestrict ν D) ε D f t = clockApprox ν ε (halfSpeed f) (2 * t) := by
  have hs : stopTimeAt (pathExitTime D) t f = t := by
    rw [← ENNReal.coe_inj, coe_stopTimeAt, min_eq_right ht]
  rw [clockApprox_halfSpeed, mollPCAF, hs]
  have e : ∀ u ≤ t, mollDens (twoRestrict ν D) ε (f u) = 2 * mollDens ν ε (f u) := fun u hu => by
    rw [mollDens_smul, mollDens_restrict hε ν hD.measurableSet (hball u hu)]
    simp
  rw [timeIntegral_congr e, timeIntegral_const_mul]

/-- **Bridge 3, the approximations**: from `x ∈ D`, almost surely, for all `s` before the exit, the clock approximations at scales `c 2^{-k}` converge uniformly on `[0, 2s]`
to PW's PCAF. -/
theorem ae_forall_clockApprox_close_scaled (hd : 2 ≤ d) (hδ0 : 0 < δ) (hν : IsLocallyDecaying δ ν) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {x : Euc d} (hx : x ∈ D) {c : ℝ} (hc : 0 < c) :
    ∀ᵐ ω ∂euclideanWienerLaw d, ∀ s : ℝ≥0, (s : ℝ≥0∞) < pathExitTime D (startAt x ω) → ∀ η : ℝ, 0 < η →
      ∀ᶠ k : ℕ in atTop, ∀ t ≤ s, |clockApprox ν (c * (1 / 2) ^ k) (pathFrom x ω) (2 * t) -
        (measurePCAF (twoRestrict ν D) D (startAt x ω) t : ℝ)| < η := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨C, hdec⟩ := exists_decayCondition_twoRestrict hν hDb
  haveI := isFiniteMeasure_twoRestrict (ν := ν) hDb
  obtain ⟨A, hA, hg⟩ := hdec.globalDecay hd1 hDb (twoRestrict_compl hD)
  obtain ⟨R, hR⟩ := hDb.subset_ball (0 : Euc d)
  have hρ : twoRestrict ν D (closedBall 0 R)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 (hR.trans ball_subset_closedBall)) (twoRestrict_compl hD)
  filter_upwards [ae_tendstoUniformly_mollPCAF_scaled hd hρ hA.le hδ0 hdec.2.1 hg hD hR hx hc] with ω hω s hs η hη
  set f := startAt x ω with hf
  have hKD : f '' Set.Iic s ⊆ D := by
    rintro _ ⟨u, hu, rfl⟩
    exact mem_of_lt_pathExitTime ((ENNReal.coe_le_coe.2 hu).trans_lt hs)
  obtain ⟨ε₀, hε₀, hthick⟩ := (isCompact_image_Iic f s).exists_thickening_subset_open hD hKD
  have hscale : ∀ᶠ k : ℕ in atTop, c * dyadicScale k < ε₀ := by
    have ht : Tendsto (fun k : ℕ => c * dyadicScale k) atTop (𝓝 (c * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul c
    rw [mul_zero] at ht
    exact ht.eventually_lt_const hε₀
  have hclose := Metric.tendstoUniformly_iff.1 hω η hη
  filter_upwards [hscale, hclose] with k hk1 hk2 t ht
  have hball : ∀ u ≤ t, ball (f u) (c * dyadicScale k) ⊆ D := fun u hu =>
    (ball_subset_ball hk1.le).trans ((ball_subset_thickening (mem_image_of_mem f (hu.trans ht)) ε₀).trans hthick)
  have htτ : (t : ℝ≥0∞) ≤ pathExitTime D f := ((ENNReal.coe_le_coe.2 ht).trans_lt hs).le
  have e := mollPCAF_twoRestrict_eq (ν := ν) (mul_pos hc (dyadicScale_pos k)) hD htτ hball
  have hh := hk2 t
  rw [e, Real.dist_eq, halfSpeed_startAt, abs_sub_comm] at hh
  exact hh

theorem ae_forall_clockApprox_close (hd : 2 ≤ d) (hδ0 : 0 < δ) (hν : IsLocallyDecaying δ ν) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {x : Euc d} (hx : x ∈ D) :
    ∀ᵐ ω ∂euclideanWienerLaw d, ∀ s : ℝ≥0, (s : ℝ≥0∞) < pathExitTime D (startAt x ω) → ∀ η : ℝ, 0 < η →
      ∀ᶠ k : ℕ in atTop, ∀ t ≤ s, |clockApprox ν ((1 / 2) ^ k) (pathFrom x ω) (2 * t) -
        (measurePCAF (twoRestrict ν D) D (startAt x ω) t : ℝ)| < η := by
  have := ae_forall_clockApprox_close_scaled (ν := ν) hd hδ0 hν hD hDb hx (c := 1) one_pos
  simpa only [one_mul] using this

end Domain

/-! ### The clock along a path -/

/-- `Λ[ν]` of T5 Lemma 6.F: the paths along which the dyadic limit exists, locally uniformly in time. -/
def ClockExists (ν : Measure (Euc d)) (w : BrownianPath d) : Prop :=
  ∃ F : ℝ≥0 → ℝ, TendstoLocallyUniformly (fun (k : ℕ) t => clockApprox ν ((1 / 2) ^ k) w t) F atTop

theorem dyadic_pos (k : ℕ) : (0 : ℝ) < (1 / 2) ^ k := by positivity

theorem tendsto_at_of_tendstoLocallyUniformly {F : ℕ → ℝ≥0 → ℝ} {f : ℝ≥0 → ℝ} (h : TendstoLocallyUniformly F f atTop) (t : ℝ≥0) :
    Tendsto (fun k => F k t) atTop (𝓝 (f t)) := by
  rw [Metric.tendstoLocallyUniformly_iff] at h
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  obtain ⟨U, hU, hk⟩ := h η hη t
  filter_upwards [hk] with k hk'
  rw [dist_comm]
  exact hk' t (mem_of_mem_nhds hU)

section Along

variable {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {w : BrownianPath d}

theorem clock_coe_eq {F : ℝ≥0 → ℝ} (hF : TendstoLocallyUniformly (fun (k : ℕ) t => clockApprox ν ((1 / 2) ^ k) w t) F atTop)
    (t : ℝ≥0) : (clock ν w t : ℝ) = F t := by
  have hex : ∃ F, TendstoLocallyUniformly (fun (k : ℕ) t => clockApprox ν ((1 / 2) ^ k) w t) F atTop := ⟨F, hF⟩
  have hc : clock ν w t = (hex.choose t).toNNReal := by
    unfold clock
    rw [dif_pos hex]
  have hu : hex.choose t = F t :=
    tendsto_nhds_unique (tendsto_at_of_tendstoLocallyUniformly hex.choose_spec t) (tendsto_at_of_tendstoLocallyUniformly hF t)
  have h0 : 0 ≤ F t := ge_of_tendsto' (tendsto_at_of_tendstoLocallyUniformly hF t) fun k => clockApprox_nonneg ν (dyadic_pos k) w t
  rw [hc, hu, Real.coe_toNNReal _ h0]

theorem ClockExists.tendsto (h : ClockExists ν w) (t : ℝ≥0) :
    Tendsto (fun k : ℕ => clockApprox ν ((1 / 2) ^ k) w t) atTop (𝓝 (clock ν w t : ℝ)) := by
  obtain ⟨F, hF⟩ := h
  rw [clock_coe_eq hF]
  exact tendsto_at_of_tendstoLocallyUniformly hF t

theorem ClockExists.tendstoLocallyUniformly (h : ClockExists ν w) :
    TendstoLocallyUniformly (fun (k : ℕ) t => clockApprox ν ((1 / 2) ^ k) w t) (fun t => (clock ν w t : ℝ)) atTop := by
  obtain ⟨F, hF⟩ := h
  have : (fun t => (clock ν w t : ℝ)) = F := funext (clock_coe_eq hF)
  rwa [this]

theorem ClockExists.clock_zero (h : ClockExists ν w) : clock ν w 0 = 0 := by
  have h1 := h.tendsto 0
  simp only [clockApprox_zero] at h1
  have h2 := tendsto_nhds_unique h1 tendsto_const_nhds
  exact_mod_cast h2

theorem ClockExists.monotone (h : ClockExists ν w) : Monotone (clock ν w) := fun s t hst => by
  have := le_of_tendsto_of_tendsto' (h.tendsto s) (h.tendsto t) fun k => monotone_clockApprox ν (dyadic_pos k) w hst
  exact_mod_cast this

theorem ClockExists.continuous_coe (h : ClockExists ν w) : Continuous fun t => (clock ν w t : ℝ) :=
  h.tendstoLocallyUniformly.continuous (Frequently.of_forall fun k => continuous_clockApprox ν (dyadic_pos k) w)

theorem ClockExists.continuous (h : ClockExists ν w) : Continuous (clock ν w) :=
  continuous_induced_rng.2 h.continuous_coe

/-- `θ_s Λ[ν] ⊂ Λ[ν]` (T5 Lemma 6.F(c)). -/
theorem ClockExists.shift (h : ClockExists ν w) (s : ℝ≥0) : ClockExists ν (shiftPath s w) := by
  refine ⟨fun t => (clock ν w (s + t) : ℝ) - clock ν w s, ?_⟩
  have hL := h.tendstoLocallyUniformly
  rw [Metric.tendstoLocallyUniformly_iff] at hL ⊢
  intro η hη x
  obtain ⟨U₁, hU₁, h₁⟩ := hL (η / 2) (half_pos hη) (s + x)
  have hcont : Continuous fun t : ℝ≥0 => s + t := by fun_prop
  refine ⟨(fun t => s + t) ⁻¹' U₁, hcont.continuousAt.preimage_mem_nhds hU₁, ?_⟩
  have hs := (Metric.tendsto_nhds.1 (h.tendsto s)) (η / 2) (half_pos hη)
  filter_upwards [h₁, hs] with k hk1 hk2 y hy
  have h3 := hk1 (s + y) hy
  have eadd := clockApprox_add ν (dyadic_pos k) w s y
  rw [Real.dist_eq] at h3 hk2 ⊢
  rw [abs_lt] at h3 hk2 ⊢
  constructor <;> linarith [h3.1, h3.2, hk2.1, hk2.2]

/-- The additivity, with no exceptional set beyond `Λ[ν]`, simultaneously in `s, t` (T5 Lemma 6.F(c)). -/
theorem ClockExists.clock_add (h : ClockExists ν w) (s t : ℝ≥0) :
    clock ν w (s + t) = clock ν w s + clock ν (shiftPath s w) t := by
  have h1 := (h.shift s).tendsto t
  have h2 : Tendsto (fun k : ℕ => clockApprox ν ((1 / 2) ^ k) (shiftPath s w) t) atTop
      (𝓝 ((clock ν w (s + t) : ℝ) - clock ν w s)) := by
    refine ((h.tendsto (s + t)).sub (h.tendsto s)).congr fun k => ?_
    rw [clockApprox_add ν (dyadic_pos k) w s t]
    ring
  have h3 := tendsto_nhds_unique h1 h2
  apply NNReal.eq
  push_cast
  linarith

/-- The clock as a measurable function of the path (T5 Lemma 6.F(g)). -/
theorem ClockExists.clock_eq_limsup (h : ClockExists ν w) (t : ℝ≥0) :
    clock ν w t = (limsup (fun k : ℕ => ENNReal.ofReal (clockApprox ν ((1 / 2) ^ k) w t)) atTop).toNNReal := by
  have hl : Tendsto (fun k : ℕ => ENNReal.ofReal (clockApprox ν ((1 / 2) ^ k) w t)) atTop (𝓝 (ENNReal.ofReal (clock ν w t))) :=
    ENNReal.tendsto_ofReal (h.tendsto t)
  rw [hl.limsup_eq]
  simp

end Along

/-! ### Existence from every start -/

section Whole

variable {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {δ : ℝ}

/-- **T5 Lemma 6.F(a), general case**: from every `x`, almost surely the dyadic limit exists, locally uniformly in time. -/
theorem ae_clockExists (hd : 2 ≤ d) (hδ0 : 0 < δ) (hν : IsLocallyDecaying δ ν) (x : Euc d) :
    ∀ᵐ ω ∂euclideanWienerLaw d, ClockExists ν (pathFrom x ω) := by
  set D : ℕ → Set (Euc d) := fun n => ball 0 ((n : ℝ) + 1 + ‖x‖) with hDdef
  have hxD : ∀ n, x ∈ D n := fun n => by
    rw [hDdef, mem_ball_zero_iff]
    have : (0 : ℝ) ≤ n := by positivity
    linarith
  have hae := ae_all_iff.2 fun n => ae_forall_clockApprox_close (ν := ν) hd hδ0 hν (D := D n) isOpen_ball isBounded_ball (hxD n)
  filter_upwards [hae] with ω hω
  set f := startAt x ω with hf
  -- every bounded time is before the exit from a large ball
  have hbig : ∀ T : ℝ≥0, ∃ n, (T : ℝ≥0∞) < pathExitTime (D n) f := by
    intro T
    obtain ⟨R, hR⟩ := (isCompact_image_Iic f (T + 1)).isBounded.subset_closedBall (0 : Euc d)
    obtain ⟨n, hn⟩ := exists_nat_gt R
    refine ⟨n, lt_of_lt_of_le (ENNReal.coe_lt_coe.2 (lt_add_one T)) ?_⟩
    rw [le_pathExitTime_iff]
    intro u hu
    have h1 := hR (mem_image_of_mem f (show u ≤ T + 1 from hu.le))
    rw [mem_closedBall_zero_iff] at h1
    rw [hDdef, mem_ball_zero_iff]
    have := norm_nonneg x
    linarith
  have hhalf : ∀ t : ℝ≥0, 2 * (t / 2) = t := fun t => mul_div_cancel₀ _ two_ne_zero
  have hexlim : ∀ t : ℝ≥0, ∃ L : ℝ, Tendsto (fun k : ℕ => clockApprox ν ((1 / 2) ^ k) (pathFrom x ω) t) atTop (𝓝 L) := by
    intro t
    obtain ⟨n, hn⟩ := hbig (t / 2)
    refine ⟨measurePCAF (twoRestrict ν (D n)) (D n) f (t / 2), Metric.tendsto_nhds.2 fun η hη => ?_⟩
    filter_upwards [hω n (t / 2) hn η hη] with k hk
    have := hk (t / 2) le_rfl
    rwa [hhalf, ← Real.dist_eq] at this
  choose F hF using hexlim
  refine ⟨F, ?_⟩
  rw [Metric.tendstoLocallyUniformly_iff]
  intro η hη x₀
  obtain ⟨n, hn⟩ := hbig ((x₀ + 1) / 2)
  refine ⟨Set.Iio (x₀ + 1), Iio_mem_nhds (lt_add_one x₀), ?_⟩
  filter_upwards [hω n ((x₀ + 1) / 2) hn η hη] with k hk y hy
  have hy2 : y / 2 ≤ (x₀ + 1) / 2 := div_le_div_of_nonneg_right (le_of_lt hy) (by positivity)
  have hFy : F y = measurePCAF (twoRestrict ν (D n)) (D n) f (y / 2) := by
    refine tendsto_nhds_unique (hF y) (Metric.tendsto_nhds.2 fun η' hη' => ?_)
    filter_upwards [hω n ((x₀ + 1) / 2) hn η' hη'] with k' hk'
    have := hk' (y / 2) hy2
    rwa [hhalf, ← Real.dist_eq] at this
  have h1 := hk (y / 2) hy2
  rw [hhalf] at h1
  rw [hFy, Real.dist_eq, abs_sub_comm]
  exact h1

/-- **The limit through other scales.** From every `x`, for fixed `c > 0`, almost surely the approximations at scales `c 2^{-k}` have the same limit (T5 Lemma 6.F(e): `r ε` is not dyadic). -/
theorem ae_tendsto_clockApprox_scaled (hd : 2 ≤ d) (hδ0 : 0 < δ) (hν : IsLocallyDecaying δ ν) (x : Euc d) {c : ℝ} (hc : 0 < c) :
    ∀ᵐ ω ∂euclideanWienerLaw d, ∀ t : ℝ≥0,
      Tendsto (fun k : ℕ => clockApprox ν (c * (1 / 2) ^ k) (pathFrom x ω) t) atTop (𝓝 (clock ν (pathFrom x ω) t : ℝ)) := by
  set D : ℕ → Set (Euc d) := fun n => ball 0 ((n : ℝ) + 1 + ‖x‖) with hDdef
  have hxD : ∀ n, x ∈ D n := fun n => by
    rw [hDdef, mem_ball_zero_iff]
    have : (0 : ℝ) ≤ n := by positivity
    linarith
  have hae1 := ae_all_iff.2 fun n => ae_forall_clockApprox_close (ν := ν) hd hδ0 hν (D := D n) isOpen_ball isBounded_ball (hxD n)
  have hae2 := ae_all_iff.2 fun n => ae_forall_clockApprox_close_scaled (ν := ν) hd hδ0 hν (D := D n) isOpen_ball isBounded_ball (hxD n) hc
  filter_upwards [hae1, hae2, ae_clockExists hd hδ0 hν x] with ω h1 h2 hex t
  set f := startAt x ω with hf
  have hbig : ∃ n, ((t / 2 : ℝ≥0) : ℝ≥0∞) < pathExitTime (D n) f := by
    obtain ⟨R, hR⟩ := (isCompact_image_Iic f (t / 2 + 1)).isBounded.subset_closedBall (0 : Euc d)
    obtain ⟨n, hn⟩ := exists_nat_gt R
    refine ⟨n, lt_of_lt_of_le (ENNReal.coe_lt_coe.2 (lt_add_one (t / 2))) ?_⟩
    rw [le_pathExitTime_iff]
    intro u hu
    have h3 := hR (mem_image_of_mem f (show u ≤ t / 2 + 1 from hu.le))
    rw [mem_closedBall_zero_iff] at h3
    rw [hDdef, mem_ball_zero_iff]
    have := norm_nonneg x
    linarith
  obtain ⟨n, hn⟩ := hbig
  have hhalf : 2 * (t / 2) = t := mul_div_cancel₀ _ two_ne_zero
  have hL1 : Tendsto (fun k : ℕ => clockApprox ν ((1 / 2) ^ k) (pathFrom x ω) t) atTop
      (𝓝 (measurePCAF (twoRestrict ν (D n)) (D n) f (t / 2) : ℝ)) := by
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    filter_upwards [h1 n (t / 2) hn η hη] with k hk
    have := hk (t / 2) le_rfl
    rwa [hhalf, ← Real.dist_eq] at this
  have hL2 : Tendsto (fun k : ℕ => clockApprox ν (c * (1 / 2) ^ k) (pathFrom x ω) t) atTop
      (𝓝 (measurePCAF (twoRestrict ν (D n)) (D n) f (t / 2) : ℝ)) := by
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    filter_upwards [h2 n (t / 2) hn η hη] with k hk
    have := hk (t / 2) le_rfl
    rwa [hhalf, ← Real.dist_eq] at this
  rw [tendsto_nhds_unique (hex.tendsto t) hL1]
  exact hL2

/-- **Bridge 3, first half** (`ae_measurePCAF_eq_pwClock` of `Prototype/Bridges.lean`, with `δ > 0`): from every `x ∈ D`, PW's PCAF of `2ν|_D` is the killed clock. -/
theorem ae_measurePCAF_eq_pwClock' (hd : 2 ≤ d) (hδ0 : 0 < δ) (hν : IsLocallyDecaying δ ν) {D : Set (Euc d)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {x : Euc d} (hx : x ∈ D) :
    ∀ᵐ ω ∂euclideanWienerLaw d, ∀ s, measurePCAF (twoRestrict ν D) D (startAt x ω) s = pwClock ν D (startAt x ω) s := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨C, hdec⟩ := exists_decayCondition_twoRestrict hν hDb
  haveI := isFiniteMeasure_twoRestrict (ν := ν) hDb
  obtain ⟨A, hA, hg⟩ := hdec.globalDecay hd1 hDb (twoRestrict_compl hD)
  obtain ⟨R, hR⟩ := hDb.subset_ball (0 : Euc d)
  have hρ : twoRestrict ν D (closedBall 0 R)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 (hR.trans ball_subset_closedBall)) (twoRestrict_compl hD)
  filter_upwards [ae_forall_clockApprox_close (ν := ν) hd hδ0 hν hD hDb hx, ae_clockExists (ν := ν) hd hδ0 hν x,
    measurePCAF_pathwise hd hρ hA.le hdec.1 hdec.2.1 hg hD hR x hx, ae_startAt_zero x] with ω hclose hex hpath h0
  obtain ⟨-, hmono, hcont, hfrozen, -⟩ := hpath
  set f := startAt x ω with hf
  set a := measurePCAF (twoRestrict ν D) D f with ha
  set τ := pathExitTime D f with hτ
  have hbefore : ∀ s : ℝ≥0, (s : ℝ≥0∞) < τ → a s = clock ν (pathFrom x ω) (2 * s) := by
    intro s hs
    have h1 : Tendsto (fun k : ℕ => clockApprox ν ((1 / 2) ^ k) (pathFrom x ω) (2 * s)) atTop (𝓝 (a s : ℝ)) := by
      refine Metric.tendsto_nhds.2 fun η hη => ?_
      filter_upwards [hclose s hs η hη] with k hk
      have := hk s le_rfl
      rwa [← Real.dist_eq] at this
    exact NNReal.eq (tendsto_nhds_unique h1 (hex.tendsto (2 * s)))
  intro s
  have hpw : pwClock ν D f s = clock ν (pathFrom x ω) (2 * (min (s : ℝ≥0∞) τ).toNNReal) := by
    unfold pwClock
    rw [hf, halfSpeed_startAt]
  rw [hpw]
  by_cases hs : (s : ℝ≥0∞) < τ
  · rw [min_eq_left hs.le, ENNReal.toNNReal_coe]
    exact hbefore s hs
  · rw [not_lt] at hs
    have hfin : τ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hs
    rw [min_eq_right hs]
    set τ' := τ.toNNReal with hτ'
    have hτc : (τ' : ℝ≥0∞) = τ := ENNReal.coe_toNNReal hfin
    have hfr : a s = a τ' := by
      have h1 := hfrozen s hs
      have h2 := hfrozen τ' hτc.ge
      exact ENNReal.coe_inj.1 (h1.trans h2.symm)
    rw [hfr]
    have hpos : 0 < τ' := by
      obtain ⟨t, ht, hle⟩ := exists_pos_le_pathExitTime hD (f := f) (by rw [h0]; exact hx)
      refine ht.trans_le ?_
      rw [← ENNReal.coe_le_coe, hτc]
      exact hle
    have hc2 : Continuous fun t : ℝ≥0 => clock ν (pathFrom x ω) (2 * t) :=
      hex.continuous.comp (continuous_const.mul continuous_id)
    have heq : Set.EqOn a (fun t : ℝ≥0 => clock ν (pathFrom x ω) (2 * t)) (Set.Iio τ') := fun t ht =>
      hbefore t (by rw [← hτc]; exact ENNReal.coe_lt_coe.2 ht)
    have hcl := heq.closure hcont hc2
    have hne : (Set.Iio τ').Nonempty := ⟨0, hpos⟩
    rw [closure_Iio' hne] at hcl
    exact hcl (mem_Iic.2 le_rfl)

end Whole

end GMCTilings
