import GMCTilings.Environment.ExtAvgMeas
import GMCTilings.Environment.LBMResolvent

/-!
# The exterior clocks (T5 Theorem 6.5, Step 4) and the escape of the LBM (T5 Lemma 6.4, (6.10))

* `capK K μ`: `μ|_K` when `μ(K) < ∞`, else `0`; a measurable map to finite measures;
* `wt R k f N = f · χ_R`: the weight of a test function `f ∈ C_c` and the cutoff computed from `N`;
* `extClock R k f q w s = clockLS (wMeas (capK (supp f) q.1) (wt R k f q.2)) w s`: the clock of `f χ_R ν` along `w`, a jointly
  measurable function of an environment `q` and the path (`measurable_extClock`);
* `occM X χ t`: the occupation measure of `χ(X_u) du` on `(0, t]`, pushed forward by `X`;
* `extClock_eq_lintegral_occM` (**Step 4**): along a good path, the clock of `f χ_R ν` computed from the *exterior part* of the
  environment is `∫ f dO_s`, with `O_s` the occupation measure of `χ_R(X_u) du` up to the LBM time `F(s)`;
* `ae_lintegral_closedBall_lt_top` (**Lemma 6.4, (6.10)**): along a full field, the LBM spends a finite time in every ball.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace GMCTilings.Environment

open GMCTilings GMCTilings.Voronoi BouRabeeGwynne HigherDimLQGMetric ParameterizedWalk

variable {d : ℕ}

/-! ### Truncated measures -/

open Classical in
/-- `μ|_K` if `μ(K) < ∞`, and `0` otherwise. -/
noncomputable def capK (K : Set (Euc d)) (μ : Measure (Euc d)) : Measure (Euc d) :=
  if μ K < ⊤ then μ.restrict K else 0

lemma measurable_capK {K : Set (Euc d)} (hK : MeasurableSet K) : Measurable (capK K) := by
  have h1 : MeasurableSet {μ : Measure (Euc d) | μ K < ⊤} := measurableSet_lt (Measure.measurable_coe hK) measurable_const
  have h2 : Measurable fun μ : Measure (Euc d) => μ.restrict K := Measure.measurable_of_measurable_coe _ fun A hA => by
    simp_rw [Measure.restrict_apply hA]
    exact Measure.measurable_coe (hA.inter hK)
  unfold capK
  exact Measurable.ite h1 h2 measurable_const

lemma isFiniteMeasure_capK (K : Set (Euc d)) (μ : Measure (Euc d)) : IsFiniteMeasure (capK K μ) := by
  unfold capK
  split_ifs with h
  · exact ⟨by rw [Measure.restrict_apply_univ]; exact h⟩
  · infer_instance

lemma capK_eq {K : Set (Euc d)} {μ : Measure (Euc d)} (h : μ K < ⊤) : capK K μ = μ.restrict K := if_pos h

/-! ### The weights -/

lemma measurable_cutN_left (R k : ℕ) (N : Config (Euc d)) : Measurable (cutN R k N) :=
  Measurable.comp (g := fun p : Config (Euc d) × Euc d => cutN R k p.1 p.2) (f := fun y : Euc d => (N, y))
    (measurable_cutN R k) (measurable_const.prodMk measurable_id)

/-- The weight `f · χ_R`, with the cutoff computed from `N`. -/
noncomputable def wt (R k : ℕ) (f : Euc d → ℝ≥0) (N : Config (Euc d)) (y : Euc d) : ℝ≥0 :=
  f y * Real.toNNReal (cutN R k N y)

lemma measurable_wt (R k : ℕ) {f : Euc d → ℝ≥0} (hf : Measurable f) :
    Measurable fun p : Config (Euc d) × Euc d => wt R k f p.1 p.2 :=
  (hf.comp measurable_snd).mul (measurable_real_toNNReal.comp (measurable_cutN R k))

lemma continuous_wt (R k : ℕ) {f : Euc d → ℝ≥0} (hf : Continuous f) {N : Config (Euc d)} (hN : LocFinite N)
    (htop : N univ = ⊤) : Continuous (wt R k f N) :=
  hf.mul (continuous_real_toNNReal.comp (continuous_cutN hN htop R k))

lemma hasCompactSupport_wt (R k : ℕ) {f : Euc d → ℝ≥0} (hfc : HasCompactSupport f) (N : Config (Euc d)) :
    HasCompactSupport (wt R k f N) :=
  hfc.mul_right

lemma cutN_eq_zero_of_notMem {R k : ℕ} {N : Config (Euc d)} {y : Euc d} (hy : y ∉ exteriorSet R) : cutN R k N y = 0 := by
  have hy' : ‖y‖ ≤ R := by
    have : y ∈ closedBall (0 : Euc d) R := not_not.1 hy
    simpa using this
  have h0 : ‖y‖ - R - 1 - (kRadE k N y).toReal ≤ 0 := by
    have := ENNReal.toReal_nonneg (a := kRadE k N y)
    linarith
  exact max_eq_left ((min_le_right _ _).trans h0)

lemma wt_eq_zero_of_notMem {R k : ℕ} {f : Euc d → ℝ≥0} {N : Config (Euc d)} {y : Euc d}
    (hy : y ∉ tsupport f ∩ exteriorSet R) : wt R k f N y = 0 := by
  rcases not_and_or.1 hy with h | h
  · simp [wt, image_eq_zero_of_notMem_tsupport h]
  · simp [wt, cutN_eq_zero_of_notMem h]

/-! ### The exterior clock -/

attribute [local irreducible] mollTest

/-- **The exterior clock**: the clock of `f χ_R ν` along `w`, computed from an environment `q = (ν, N)`. -/
noncomputable def extClock (R k : ℕ) (f : Euc d → ℝ≥0) (q : EnvPair d) (w : BrownianPath d) (s : ℝ≥0) : ℝ≥0 :=
  clockLS (wMeas (capK (tsupport f) q.1) (wt R k f q.2)) w s

lemma measurable_mollDens_wt (R k : ℕ) {f : Euc d → ℝ≥0} (hf : Measurable f) {ε : ℝ} (hε : 0 < ε) {K : Set (Euc d)}
    (hK : MeasurableSet K) :
    Measurable fun p : EnvPair d × Euc d => mollDens (wMeas (capK K p.1.1) (wt R k f p.1.2)) ε p.2 := by
  have hwt : ∀ N : Config (Euc d), Measurable (wt R k f N) := fun N =>
    (measurable_wt R k hf).comp (measurable_const.prodMk measurable_id)
  have hw1 : Measurable fun z : (EnvPair d × Euc d) × Euc d => (wt R k f z.1.1.2 z.2 : ℝ) :=
    (Measurable.comp (g := fun p : Config (Euc d) × Euc d => wt R k f p.1 p.2)
      (f := fun z : (EnvPair d × Euc d) × Euc d => (z.1.1.2, z.2)) (measurable_wt R k hf)
      ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)).coe_nnreal_real
  have hw2 : Measurable fun z : (EnvPair d × Euc d) × Euc d => mollTest ε z.1.2 z.2 :=
    Measurable.comp (g := fun p : Euc d × Euc d => mollTest ε p.1 p.2)
      (f := fun z : (EnvPair d × Euc d) × Euc d => (z.1.2, z.2)) (continuous_mollTest_uncurry hε).measurable
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hint : Measurable fun z : (EnvPair d × Euc d) × Euc d => (wt R k f z.1.1.2 z.2 : ℝ) * mollTest ε z.1.2 z.2 :=
    hw1.mul hw2
  have hnn : ∀ z : (EnvPair d × Euc d) × Euc d, 0 ≤ (wt R k f z.1.1.2 z.2 : ℝ) * mollTest ε z.1.2 z.2 := fun z =>
    mul_nonneg (NNReal.coe_nonneg _) (mollTest_nonneg hε _ _)
  have e : ∀ p : EnvPair d × Euc d, mollDens (wMeas (capK K p.1.1) (wt R k f p.1.2)) ε p.2 =
      (∫⁻ y, ENNReal.ofReal ((wt R k f p.1.2 y : ℝ) * mollTest ε p.2 y) ∂(capK K p.1.1)).toReal := by
    intro p
    rw [mollDens_wMeas _ (hwt p.1.2), integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => hnn ((p, y)))
      (hint.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable]
  simp_rw [e]
  exact (measurable_lintegral_of_finite ((measurable_capK hK).comp (measurable_fst.comp measurable_fst))
    (fun p => isFiniteMeasure_capK K _) hint.ennreal_ofReal).ennreal_toReal

lemma measurable_clockApprox_wt (R k : ℕ) {f : Euc d → ℝ≥0} (hf : Measurable f) {ε : ℝ} (hε : 0 < ε) {K : Set (Euc d)}
    (hK : MeasurableSet K) (t : ℝ≥0) :
    Measurable fun p : EnvPair d × BrownianPath d => clockApprox (wMeas (capK K p.1.1) (wt R k f p.1.2)) ε p.2 t := by
  have h1 : Measurable fun r : (EnvPair d × BrownianPath d) × ℝ => r.1.2 r.2.toNNReal :=
    measurable_comp_toNNReal (Z := fun r : (EnvPair d × BrownianPath d) × ℝ => r.1.2) (T := fun r => r.2)
      (measurable_snd.comp measurable_fst) measurable_snd
  have hg : Measurable fun r : (EnvPair d × BrownianPath d) × ℝ =>
      mollDens (wMeas (capK K r.1.1.1) (wt R k f r.1.1.2)) ε (r.1.2 r.2.toNNReal) :=
    Measurable.comp (g := fun p : EnvPair d × Euc d => mollDens (wMeas (capK K p.1.1) (wt R k f p.1.2)) ε p.2)
      (f := fun r : (EnvPair d × BrownianPath d) × ℝ => (r.1.1, r.1.2 r.2.toNNReal)) (measurable_mollDens_wt R k hf hε hK)
      ((measurable_fst.comp measurable_fst).prodMk h1)
  have e : (fun p : EnvPair d × BrownianPath d => clockApprox (wMeas (capK K p.1.1) (wt R k f p.1.2)) ε p.2 t) =
      fun p => ∫ u in Set.Ioc (0 : ℝ) t, mollDens (wMeas (capK K p.1.1) (wt R k f p.1.2)) ε (p.2 u.toNNReal) := by
    funext p
    rw [clockApprox_eq_timeIntegral, timeIntegral, intervalIntegral.integral_of_le t.coe_nonneg]
  rw [e]
  exact (hg.stronglyMeasurable.integral_prod_right').measurable

lemma measurable_extClock (R k : ℕ) {f : Euc d → ℝ≥0} (hf : Measurable f) (s : ℝ≥0) :
    Measurable fun p : EnvPair d × BrownianPath d => extClock R k f p.1 p.2 s := by
  unfold extClock clockLS
  exact ENNReal.measurable_toNNReal.comp (Measurable.limsup fun j =>
    (measurable_clockApprox_wt R k hf (dyadic_pos j) (isClosed_tsupport f).measurableSet s).ennreal_ofReal)

/-! ### The occupation measure -/

/-- The occupation measure of `χ(X_u) du` on `(0, t]`, pushed forward by `X`. -/
noncomputable def occM (X : C(ℝ≥0, Euc d)) (χ : Euc d → ℝ) (t : ℝ) : Measure (Euc d) :=
  ((volume.restrict (Ioc (0 : ℝ) t)).withDensity fun u => ENNReal.ofReal (χ (X u.toNNReal))).map fun u => X u.toNNReal

lemma measurable_pathEval (X : C(ℝ≥0, Euc d)) : Measurable fun u : ℝ => X u.toNNReal :=
  (X.continuous.comp continuous_real_toNNReal).measurable

lemma lintegral_occM (X : C(ℝ≥0, Euc d)) {χ : Euc d → ℝ} (hχ : Measurable χ) (t : ℝ) {g : Euc d → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ y, g y ∂occM X χ t = ∫⁻ u in Ioc (0 : ℝ) t, ENNReal.ofReal (χ (X u.toNNReal)) * g (X u.toNNReal) := by
  have h1 : Measurable fun u : ℝ => ENNReal.ofReal (χ (X u.toNNReal)) := (hχ.comp (measurable_pathEval X)).ennreal_ofReal
  have h2 : Measurable fun u : ℝ => g (X u.toNNReal) := hg.comp (measurable_pathEval X)
  rw [occM, lintegral_map hg (measurable_pathEval X), lintegral_withDensity_eq_lintegral_mul _ h1 h2]
  rfl

lemma occM_univ_le (X : C(ℝ≥0, Euc d)) {χ : Euc d → ℝ} (hχ : Measurable χ) (hχ1 : ∀ z, χ z ≤ 1) (t : ℝ) :
    occM X χ t univ ≤ ENNReal.ofReal t := by
  rw [← setLIntegral_one, setLIntegral_univ, lintegral_occM X hχ t measurable_const]
  calc ∫⁻ u in Ioc (0 : ℝ) t, ENNReal.ofReal (χ (X u.toNNReal)) * 1 ≤ ∫⁻ _ in Ioc (0 : ℝ) t, 1 := by
        refine lintegral_mono fun u => ?_
        rw [mul_one]
        exact ENNReal.ofReal_le_one.2 (hχ1 _)
    _ = ENNReal.ofReal t := by rw [setLIntegral_const, one_mul, Real.volume_Ioc, sub_zero]

lemma isFiniteMeasure_occM (X : C(ℝ≥0, Euc d)) {χ : Euc d → ℝ} (hχ : Measurable χ) (hχ1 : ∀ z, χ z ≤ 1) (t : ℝ) :
    IsFiniteMeasure (occM X χ t) :=
  ⟨(occM_univ_le X hχ hχ1 t).trans_lt ENNReal.ofReal_lt_top⟩

lemma integral_occM (X : C(ℝ≥0, Euc d)) {χ : Euc d → ℝ} (hχ : Measurable χ) (hχ0 : ∀ z, 0 ≤ χ z) (t : ℝ)
    {g : Euc d → ℝ} (hg : Measurable g) :
    ∫ y, g y ∂occM X χ t = ∫ u in Ioc (0 : ℝ) t, χ (X u.toNNReal) * g (X u.toNNReal) := by
  have h1 : Measurable fun u : ℝ => ENNReal.ofReal (χ (X u.toNNReal)) := (hχ.comp (measurable_pathEval X)).ennreal_ofReal
  rw [occM, integral_map (measurable_pathEval X).aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (f := fun u : ℝ => ENNReal.ofReal (χ (X u.toNNReal))) h1
      (ae_of_all _ fun u => ENNReal.ofReal_lt_top) (fun u => g (X u.toNNReal))]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (hχ0 _)]

/-! ### Step 4: the exterior clock is the occupation time -/

lemma wMeas_capK_restrict {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] (R k : ℕ) {f : Euc d → ℝ≥0}
    (hfc : HasCompactSupport f) (N : Config (Euc d)) :
    wMeas (capK (tsupport f) (ν.restrict (exteriorSet R))) (wt R k f N) = wMeas ν (wt R k f N) := by
  have hEm : MeasurableSet (exteriorSet R : Set (Euc d)) := measurableSet_exteriorSet R
  have hKm : MeasurableSet (tsupport f) := (isClosed_tsupport f).measurableSet
  have hK : (ν.restrict (exteriorSet R)) (tsupport f) < ⊤ :=
    (Measure.restrict_apply_le _ _).trans_lt (hfc.isCompact.measure_lt_top)
  rw [capK_eq hK, Measure.restrict_restrict hKm]
  show (ν.restrict (tsupport f ∩ exteriorSet R)).withDensity (fun y => (wt R k f N y : ℝ≥0∞)) =
    ν.withDensity fun y => (wt R k f N y : ℝ≥0∞)
  rw [← withDensity_indicator (hKm.inter hEm)]
  have e : (tsupport f ∩ exteriorSet R).indicator (fun y => (wt R k f N y : ℝ≥0∞)) = fun y => (wt R k f N y : ℝ≥0∞) := by
    funext y
    by_cases hy : y ∈ tsupport f ∩ exteriorSet R
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy, wt_eq_zero_of_notMem hy, ENNReal.coe_zero]
  rw [e]

lemma extClock_eq_ofReal_occInt {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {N : Config (Euc d)} (hN : LocFinite N)
    (htop : N univ = ⊤) (R k : ℕ) {f : Euc d → ℝ≥0} (hf : Continuous f) (hfc : HasCompactSupport f) {w : BrownianPath d}
    (hν : ClockExists ν w) (hF : IsFullClock (clock ν w))
    (hνf : ClockExists (wMeas ν (wt R k f (N.restrict (exteriorSet R)))) w) (s : ℝ≥0) :
    (extClock R k f (extPart R (ν, N)) w s : ℝ≥0∞) = ENNReal.ofReal (occInt hF w (wt R k f (N.restrict (exteriorSet R))) s) := by
  have hNe1 : LocFinite (N.restrict (exteriorSet R)) := hN.restrict _
  have hNe2 : N.restrict (exteriorSet R) univ = ⊤ := by
    rw [Measure.restrict_apply_univ]; exact measure_exteriorSet_eq_top hN htop R
  have hφc := continuous_wt R k hf hNe1 hNe2
  have hφs := hasCompactSupport_wt R k hfc (N.restrict (exteriorSet R))
  have := isFiniteMeasure_wMeas ν hφc hφs
  have e1 : extClock R k f (extPart R (ν, N)) w s = clockLS (wMeas ν (wt R k f (N.restrict (exteriorSet R)))) w s := by
    unfold extClock
    rw [show (extPart R (ν, N)).1 = ν.restrict (exteriorSet R) from rfl,
      show (extPart R (ν, N)).2 = N.restrict (exteriorSet R) from rfl, wMeas_capK_restrict R k hfc]
  rw [e1, ← hνf.clock_eq_clockLS s, ← clock_wMeas_eq_occInt ν hφc hφs hν hF hνf s, ENNReal.ofReal_coe_nnreal]

lemma lintegral_occM_eq_ofReal_occInt {ν : Measure (Euc d)} {N : Config (Euc d)} (hN : LocFinite N) (htop : N univ = ⊤)
    (R k : ℕ) {f : Euc d → ℝ≥0} (hf : Continuous f) {w : BrownianPath d} (hF : IsFullClock (clock ν w)) (s : ℝ≥0) :
    ∫⁻ y, (f y : ℝ≥0∞) ∂occM (lbmPath ν w).path (cutN R k (N.restrict (exteriorSet R))) (clock ν w s) =
      ENNReal.ofReal (occInt hF w (wt R k f (N.restrict (exteriorSet R))) s) := by
  have hNe1 : LocFinite (N.restrict (exteriorSet R)) := hN.restrict _
  have hNe2 : N.restrict (exteriorSet R) univ = ⊤ := by
    rw [Measure.restrict_apply_univ]; exact measure_exteriorSet_eq_top hN htop R
  have hφc := continuous_wt R k hf hNe1 hNe2
  have hχm : Measurable (cutN R k (N.restrict (exteriorSet R))) := measurable_cutN_left R k _
  rw [lintegral_occM (χ := cutN R k (N.restrict (exteriorSet R))) _ hχm _ hf.measurable.coe_nnreal_ennreal]
  have hX : ∀ u : ℝ, (lbmPath ν w).path u.toNNReal = w (hF.inv.symm u.toNNReal) := fun u => lbmPath_path_apply hF _
  simp_rw [hX]
  have hg := continuous_occIntegrand hF w hφc
  have e2 : ∀ u : ℝ, ENNReal.ofReal (cutN R k (N.restrict (exteriorSet R)) (w (hF.inv.symm u.toNNReal))) * (f (w (hF.inv.symm u.toNNReal)) : ℝ≥0∞) =
      ENNReal.ofReal ((wt R k f (N.restrict (exteriorSet R)) (w (hF.inv.symm u.toNNReal)) : ℝ)) := by
    intro u
    rw [ENNReal.ofReal_coe_nnreal, wt, ENNReal.coe_mul, mul_comm, ENNReal.ofReal]
  simp_rw [e2]
  rw [← ofReal_integral_eq_lintegral_ofReal hg.integrableOn_Ioc (ae_of_all _ fun u => NNReal.coe_nonneg _), occInt,
    intervalIntegral.integral_of_le (NNReal.coe_nonneg _)]

/-- **T5 Theorem 6.5, Step 4.** Along a path where the clocks of `ν` and of `f χ_R ν` exist and the clock of `ν` is full, the clock
of `f χ_R ν` computed from the exterior part of the environment is the integral of `f` against the occupation measure of
`χ_R(X_u) du` up to the LBM time `F(s)`. -/
theorem extClock_eq_lintegral_occM {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {N : Config (Euc d)} (hN : LocFinite N)
    (htop : N univ = ⊤) (R k : ℕ) {f : Euc d → ℝ≥0} (hf : Continuous f) (hfc : HasCompactSupport f) {w : BrownianPath d}
    (hν : ClockExists ν w) (hF : IsFullClock (clock ν w))
    (hνf : ClockExists (wMeas ν (wt R k f (N.restrict (exteriorSet R)))) w) (s : ℝ≥0) :
    (extClock R k f (extPart R (ν, N)) w s : ℝ≥0∞) =
      ∫⁻ y, (f y : ℝ≥0∞) ∂occM (lbmPath ν w).path (cutN R k (N.restrict (exteriorSet R))) (clock ν w s) := by
  rw [extClock_eq_ofReal_occInt hN htop R k hf hfc hν hF hνf s, lintegral_occM_eq_ofReal_occInt hN htop R k hf hF s]

/-! ### Lemma 6.4, (6.10): the LBM leaves every ball -/

/-- **T5 Lemma 6.4, (6.10).** Along a full field, almost surely the LBM spends a finite time in every ball. -/
theorem ae_lintegral_closedBall_lt_top (hd : 3 ≤ d) {β : ℝ} {f : DistRd d} (hf : f ∈ fullFields d β) :
    ∀ᵐ w ∂euclideanWienerLaw d, ∀ m : ℕ,
      ∫⁻ t in Ioi (0 : ℝ), (closedBall (0 : Euc d) m).indicator 1 ((lbmPath (gmc β f) w).path t.toNNReal) < ⊤ := by
  obtain ⟨hlf, hdec, hfull, hX⟩ := fullFields_props hd hf
  refine ae_all_iff.2 fun m => ?_
  set G : Euc d → ℝ≥0∞ := (closedBall (0 : Euc d) m).indicator 1 with hG
  have hGm : Measurable G := measurable_one.indicator measurableSet_closedBall
  have hjoint : Measurable fun p : ℝ × BrownianPath d => G ((lbmPath (gmc β f) p.2).path p.1.toNNReal) :=
    hGm.comp (measurable_lbm_time hX)
  refine ae_lt_top' (hjoint.lintegral_prod_left').aemeasurable ?_
  rw [← lintegral_occMeasure' hX hGm, occMeasure_eq hd hdec hfull hX, lintegral_withDensity_eq_lintegral_mul _ measurable_greenK hGm]
  have hle : ∫⁻ y, ((greenK : Euc d → ℝ≥0∞) * G) y ∂(gmc β f) ≤ ∫⁻ y in ball (0 : Euc d) ((m : ℝ) + 1), greenK y ∂(gmc β f) := by
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun y => ?_
    rw [Pi.mul_apply]
    by_cases hy : y ∈ closedBall (0 : Euc d) m
    · have hy' : y ∈ ball (0 : Euc d) ((m : ℝ) + 1) := by
        rw [mem_ball, dist_zero_right]
        rw [mem_closedBall, dist_zero_right] at hy
        linarith
      rw [hG, indicator_of_mem hy, indicator_of_mem hy', Pi.one_apply, mul_one]
    · rw [hG, indicator_of_notMem hy, mul_zero]
      exact bot_le
  exact (hle.trans_lt (lintegral_ball_greenK_lt_top hd hdec _)).ne

end GMCTilings.Environment
