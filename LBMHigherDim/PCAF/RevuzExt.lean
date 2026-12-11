import LBMHigherDim.PCAF.RevuzKernel

/-!
# The Revuz formula for all Borel `η, f` (blueprint L2, Theorem L2.10(d))

`occMeasure ν x n` (the `P_x`-expected space-time occupation measure of the clock on `(0,n]`) and `heatMeasure ν x n`
(`1_{(0,n]}(t) p_t(x,y) dt ν(dy)`) are measures on `ℝ × ℝ^d`; they agree on the π-system of rectangles `(l,u] × U`
(`U` open, `≠ univ`) by the Step-1 identity and monotone approximation of `1_U`; hence they are equal, which is the
prototype's `HasRevuzFormula` after `n → ∞`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim.PCAF

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ} {ν : Measure (Euc d)}

theorem measurable_occMap (ω : BrownianPath d) : Measurable fun t : ℝ => (t, ω t.toNNReal) :=
  measurable_id.prodMk (ω.continuous.comp continuous_real_toNNReal).measurable

theorem measurable_occKernel [IsLocallyFiniteMeasure ν] (n : ℕ) :
    Measurable fun ω : BrownianPath d => (clockKernel ν n ω).map fun t => (t, ω t.toNNReal) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have hT : MeasurableSet {p : BrownianPath d × ℝ | (p.2, p.1 p.2.toNNReal) ∈ S} :=
    (measurable_snd.prodMk (by fun_prop : Measurable fun p : BrownianPath d × ℝ => p.1 p.2.toNNReal)) hS
  have e : ∀ ω : BrownianPath d, ((clockKernel ν n ω).map fun t => (t, ω t.toNNReal)) S =
      clockKernel ν n ω (Prod.mk ω ⁻¹' {p : BrownianPath d × ℝ | (p.2, p.1 p.2.toNNReal) ∈ S}) := fun ω => by
    rw [Measure.map_apply (measurable_occMap ω) hS]; rfl
  simp_rw [e]
  exact Kernel.measurable_kernel_prodMk_left_of_finite hT fun ω => isFiniteMeasure_clockKernelFun n ω

/-- The expected space-time occupation measure of the clock on `(0,n]`. -/
noncomputable def occMeasure (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] (x : Euc d) (n : ℕ) :
    Measure (ℝ × Euc d) :=
  (bm x).bind fun ω => (clockKernel ν n ω).map fun t => (t, ω t.toNNReal)

theorem lintegral_occMeasure [IsLocallyFiniteMeasure ν] (x : Euc d) (n : ℕ) {h : ℝ × Euc d → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ p, h p ∂occMeasure ν x n = ∫⁻ ω, ∫⁻ t, h (t, ω t.toNNReal) ∂clockKernel ν n ω ∂(bm x) := by
  unfold occMeasure
  rw [Measure.lintegral_bind (measurable_occKernel n).aemeasurable hh.aemeasurable]
  exact lintegral_congr fun ω => lintegral_map hh (measurable_occMap ω)

/-- `1_{(0,n]}(t) p_t(x,y) dt ν(dy)`. -/
noncomputable def heatMeasure (ν : Measure (Euc d)) (x : Euc d) (n : ℕ) : Measure (ℝ × Euc d) :=
  ((volume.restrict (Ioc (0 : ℝ) n)).prod ν).withDensity fun p => ENNReal.ofReal (heat p.1 x p.2)

theorem lintegral_heatMeasure [SFinite ν] (x : Euc d) (n : ℕ) {h : ℝ × Euc d → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ p, h p ∂heatMeasure ν x n = ∫⁻ t in Ioc (0 : ℝ) n, ∫⁻ y, h (t, y) * ENNReal.ofReal (heat t x y) ∂ν := by
  unfold heatMeasure
  have hd : Measurable fun p : ℝ × Euc d => ENNReal.ofReal (heat p.1 x p.2) :=
    ((measurable_heat_uncurry x)).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hd hh, lintegral_prod _ (hd.mul hh).aemeasurable]
  exact lintegral_congr fun t => lintegral_congr fun y => mul_comm _ _

/-- Continuous approximations `g_j ↑ 1_U` with compact support (`U` open, `U ≠ univ`). -/
noncomputable def gApprox (U : Set (Euc d)) (j : ℕ) (y : Euc d) : ℝ :=
  min 1 ((j + 1) * infDist y Uᶜ) * max 0 (min 1 ((j + 1) - ‖y‖))

theorem continuous_gApprox (U : Set (Euc d)) (j : ℕ) : Continuous (gApprox U j) := by
  unfold gApprox
  exact (continuous_const.min (continuous_const.mul (continuous_infDist_pt _))).mul
    (continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm)))

theorem gApprox_nonneg (U : Set (Euc d)) (j : ℕ) (y : Euc d) : 0 ≤ gApprox U j y := by
  unfold gApprox
  exact mul_nonneg (le_min zero_le_one (mul_nonneg (by positivity) infDist_nonneg)) (le_max_left _ _)

theorem gApprox_eq_zero_of_norm (U : Set (Euc d)) (j : ℕ) {y : Euc d} (hy : y ∉ ball (0 : Euc d) (j + 1)) :
    gApprox U j y = 0 := by
  rw [mem_ball, dist_zero_right, not_lt] at hy
  unfold gApprox
  rw [max_eq_left (min_le_of_right_le (by linarith)), mul_zero]

theorem monotone_gApprox (U : Set (Euc d)) (y : Euc d) : Monotone fun j : ℕ => gApprox U j y := by
  intro i j hij
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  unfold gApprox
  refine mul_le_mul (min_le_min le_rfl (mul_le_mul_of_nonneg_right (by linarith) infDist_nonneg))
    (max_le_max le_rfl (min_le_min le_rfl (by linarith))) (le_max_left _ _) (le_min zero_le_one ?_)
  exact mul_nonneg (by positivity) infDist_nonneg

theorem tendsto_gApprox {U : Set (Euc d)} (hU : IsOpen U) (hUu : U ≠ univ) (y : Euc d) :
    Tendsto (fun j : ℕ => gApprox U j y) atTop (𝓝 (U.indicator 1 y)) := by
  have hc : IsClosed Uᶜ := hU.isClosed_compl
  have hne : (Uᶜ).Nonempty := nonempty_compl.mpr hUu
  by_cases hy : y ∈ U
  · rw [Set.indicator_of_mem hy, Pi.one_apply]
    have hpos : 0 < infDist y Uᶜ := (hc.notMem_iff_infDist_pos hne).mp (fun h => h hy)
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (max (1 / infDist y Uᶜ) ‖y‖)
    filter_upwards [eventually_ge_atTop N] with j hj
    have hj' : max (1 / infDist y Uᶜ) ‖y‖ ≤ j := hN.trans (by exact_mod_cast hj)
    unfold gApprox
    rw [min_eq_left, min_eq_left (by linarith [le_max_right (1 / infDist y Uᶜ) ‖y‖]), max_eq_right zero_le_one, one_mul]
    have h1 : 1 / infDist y Uᶜ ≤ j + 1 := by linarith [le_max_left (1 / infDist y Uᶜ) ‖y‖]
    rw [div_le_iff₀ hpos] at h1
    linarith
  · rw [Set.indicator_of_notMem hy]
    have h0 : infDist y Uᶜ = 0 := infDist_zero_of_mem (show y ∈ Uᶜ from hy)
    refine tendsto_const_nhds.congr fun j => ?_
    unfold gApprox
    rw [h0, mul_zero, min_eq_right zero_le_one, zero_mul]

theorem tendsto_ofReal_gApprox {U : Set (Euc d)} (hU : IsOpen U) (hUu : U ≠ univ) (y : Euc d) :
    ⨆ j : ℕ, ENNReal.ofReal (gApprox U j y) = U.indicator 1 y := by
  have hm : Monotone fun j : ℕ => ENNReal.ofReal (gApprox U j y) := fun i j hij =>
    ENNReal.ofReal_le_ofReal (monotone_gApprox U y hij)
  have hl := ENNReal.tendsto_ofReal (tendsto_gApprox hU hUu y)
  refine tendsto_nhds_unique (tendsto_atTop_iSup hm) (hl.congr fun j => rfl) |>.trans ?_
  by_cases hy : y ∈ U <;> simp [hy]

/-- Step 1 without `a < b` (for `b ≤ a` both sides vanish). -/
theorem lintegral_clockMeasure_indicator_eq' (hd : 2 ≤ d) (hMk : BMMarkovPlus d) (hOcc : BMOccupation d)
    (hG : GreenBallFacts d) (hν : IsKatoPB ν) (x : Euc d) {a b : ℝ} (ha : 0 ≤ a)
    {g : Euc d → ℝ} (hg : Continuous g) (hg0 : ∀ y, 0 ≤ g y) {r : ℝ} (hr : 0 < r)
    (hgs : ∀ y, y ∉ ball (0 : Euc d) r → g y = 0) :
    ∫⁻ ω, ∫⁻ t, ENNReal.ofReal ((Ioc a b).indicator (fun t => g (ω t.toNNReal)) t) ∂clockMeasure (pcafClock ν ω) ∂(bm x) =
      ∫⁻ y, ENNReal.ofReal (g y) * heatTime a b x y ∂ν := by
  rcases lt_or_ge a b with hab | hab
  · exact lintegral_clockMeasure_indicator_eq hd hMk hOcc hG hν x ha hab hg hg0 hr hgs
  · have he : Ioc a b = ∅ := Ioc_eq_empty (not_lt.mpr hab)
    simp [he, heatTime]

theorem lintegral_clockKernel [IsLocallyFiniteMeasure ν] (n : ℕ) {ω : BrownianPath d} (hω : ClockExists ν ω)
    (h : ℝ → ℝ≥0∞) : ∫⁻ t, h t ∂clockKernel ν n ω = ∫⁻ t in Ioc (0 : ℝ) n, h t ∂clockMeasure (pcafClock ν ω) := by
  rw [clockKernel_apply]; unfold clockKernelFun; rw [if_pos hω]

/-- **Agreement on rectangles** `(l,u] × U`. -/
theorem occMeasure_rect [IsLocallyFiniteMeasure ν] (hd : 2 ≤ d) (hMk : BMMarkovPlus d) (hOcc : BMOccupation d)
    (hG : GreenBallFacts d) (hν : IsKatoPB ν) (x : Euc d) (n : ℕ) {l u : ℝ} {U : Set (Euc d)} (hU : IsOpen U)
    (hUu : U ≠ univ) :
    occMeasure ν x n (Ioc l u ×ˢ U) = heatMeasure ν x n (Ioc l u ×ˢ U) := by
  have hR : MeasurableSet (Ioc l u ×ˢ U) := measurableSet_Ioc.prod hU.measurableSet
  set a : ℝ := max l 0 with ha
  set b : ℝ := min u n with hb
  have ha0 : 0 ≤ a := le_max_right _ _
  have hset : Ioc (0 : ℝ) n ∩ Ioc l u = Ioc a b := by rw [Ioc_inter_Ioc, max_comm, min_comm]
  have hind : ∀ t y, (Ioc l u ×ˢ U).indicator (1 : ℝ × Euc d → ℝ≥0∞) (t, y) =
      (Ioc l u).indicator 1 t * U.indicator 1 y := fun t y => by
    by_cases ht : t ∈ Ioc l u <;> by_cases hy : y ∈ U <;> simp [ht, hy, Set.indicator, Set.mem_prod]
  -- the left side
  rw [← lintegral_indicator_one hR, lintegral_occMeasure x n (measurable_one.indicator hR)]
  simp_rw [hind]
  set Ψ : ℕ → BrownianPath d → ℝ≥0∞ := fun j ω =>
    ∫⁻ t, ENNReal.ofReal ((Ioc a b).indicator (fun t => gApprox U j (ω t.toNNReal)) t) ∂clockKernel ν n ω with hΨ
  have hΨm : ∀ j, Measurable (Ψ j) := fun j => by
    refine measurable_lintegral_kernel_of_finite (fun ω => isFiniteMeasure_clockKernelFun n ω) ?_
    have hev : Measurable fun p : BrownianPath d × ℝ => p.1 p.2.toNNReal := by fun_prop
    exact ((((continuous_gApprox U j).measurable.comp hev).indicator
      (measurableSet_Ioc.preimage measurable_snd)).ennreal_ofReal)
  have hΨmono : Monotone Ψ := fun i j hij ω => lintegral_mono fun t => ENNReal.ofReal_le_ofReal
    (Set.indicator_le_indicator (monotone_gApprox U _ hij))
  have hcongr : ∀ᵐ ω ∂(bm x), ∫⁻ t, (Ioc l u).indicator 1 t * U.indicator 1 (ω t.toNNReal) ∂clockKernel ν n ω =
      ⨆ j, Ψ j ω := by
    filter_upwards [ae_clockExists hd hMk hOcc hG hν x] with ω hω
    simp only [hΨ]
    rw [← lintegral_iSup]
    · rw [lintegral_clockKernel n hω, lintegral_clockKernel n hω, ← lintegral_indicator measurableSet_Ioc,
        ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun t => ?_
      by_cases h0 : t ∈ Ioc (0 : ℝ) n
      · rw [Set.indicator_of_mem h0, Set.indicator_of_mem h0]
        by_cases hab : t ∈ Ioc a b
        · have htl : t ∈ Ioc l u := (hset ▸ hab).2
          simp_rw [Set.indicator_of_mem hab, Set.indicator_of_mem htl]
          rw [← tendsto_ofReal_gApprox hU hUu]
          simp
        · have htl : t ∉ Ioc l u := fun h => hab (hset ▸ ⟨h0, h⟩)
          simp_rw [Set.indicator_of_notMem hab, Set.indicator_of_notMem htl]
          simp
      · rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem h0]
    · intro j
      exact ((((continuous_gApprox U j).comp (ω.continuous.comp continuous_real_toNNReal)).measurable.indicator
        measurableSet_Ioc)).ennreal_ofReal
    · intro i j hij t
      exact ENNReal.ofReal_le_ofReal (Set.indicator_le_indicator (monotone_gApprox U _ hij))
  rw [lintegral_congr_ae hcongr, lintegral_iSup hΨm hΨmono]
  -- Step 1 for each approximant
  have hstep : ∀ j, ∫⁻ ω, Ψ j ω ∂(bm x) = ∫⁻ y, ENNReal.ofReal (gApprox U j y) * heatTime a b x y ∂ν := by
    intro j
    rw [← lintegral_clockMeasure_indicator_eq' hd hMk hOcc hG hν x ha0 (continuous_gApprox U j) (gApprox_nonneg U j)
      (r := j + 1) (by positivity) (fun y hy => gApprox_eq_zero_of_norm U j hy)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_clockExists hd hMk hOcc hG hν x] with ω hω
    simp only [hΨ]
    rw [lintegral_clockKernel n hω, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun t => ?_
    by_cases h0 : t ∈ Ioc (0 : ℝ) n
    · rw [Set.indicator_of_mem h0]
    · rw [Set.indicator_of_notMem h0]
      have : t ∉ Ioc a b := fun h => h0 ((hset ▸ h).1)
      rw [Set.indicator_of_notMem this]; simp
  simp_rw [hstep]
  have hhm : Measurable fun y => heatTime a b x y := by
    unfold heatTime
    exact ((measurable_heat_uncurry x).comp measurable_swap).ennreal_ofReal.lintegral_prod_right'
  have hgm : ∀ j, Measurable fun y => ENNReal.ofReal (gApprox U j y) * heatTime a b x y := fun j =>
    ((continuous_gApprox U j).measurable.ennreal_ofReal).mul hhm
  rw [← lintegral_iSup hgm
    (fun i j hij y => mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (monotone_gApprox U y hij)) bot_le)]
  simp_rw [← ENNReal.iSup_mul, tendsto_ofReal_gApprox hU hUu]
  -- the right side
  rw [← lintegral_indicator_one hR, lintegral_heatMeasure x n (measurable_one.indicator hR)]
  simp_rw [hind]
  have hk : Measurable fun p : ℝ × Euc d => (Ioc l u).indicator (1 : ℝ → ℝ≥0∞) p.1 * U.indicator 1 p.2 *
      ENNReal.ofReal (heat p.1 x p.2) :=
    (((measurable_one.indicator measurableSet_Ioc).comp measurable_fst).mul
      ((measurable_one.indicator hU.measurableSet).comp measurable_snd)).mul (measurable_heat_uncurry x).ennreal_ofReal
  rw [lintegral_lintegral_swap hk.aemeasurable]
  refine lintegral_congr fun y => ?_
  have hmh : Measurable fun t : ℝ => ENNReal.ofReal (heat t x y) :=
    (measurable_heat_uncurry x).ennreal_ofReal.comp (measurable_id.prodMk measurable_const)
  symm
  calc ∫⁻ t in Ioc (0 : ℝ) n, (Ioc l u).indicator 1 t * U.indicator 1 y * ENNReal.ofReal (heat t x y)
      = ∫⁻ t in Ioc (0 : ℝ) n, U.indicator 1 y * (Ioc l u).indicator (fun t => ENNReal.ofReal (heat t x y)) t := by
        refine lintegral_congr fun t => ?_
        by_cases ht : t ∈ Ioc l u <;> simp [ht, Set.indicator, mul_comm]
    _ = U.indicator 1 y * ∫⁻ t in Ioc (0 : ℝ) n, (Ioc l u).indicator (fun t => ENNReal.ofReal (heat t x y)) t :=
        lintegral_const_mul _ (hmh.indicator measurableSet_Ioc)
    _ = U.indicator 1 y * heatTime a b x y := by
        rw [setLIntegral_indicator measurableSet_Ioc, inter_comm, hset]; rfl

/-- The rectangles `(l,u] × U` (`U` open, `≠ univ`). -/
def rectSets (d : ℕ) : Set (Set (ℝ × Euc d)) :=
  image2 (· ×ˢ ·) {S : Set ℝ | ∃ l u, l < u ∧ Ioc l u = S} {U : Set (Euc d) | IsOpen U ∧ U ≠ univ}

theorem ball_ne_univ (hd : 1 ≤ d) (R : ℝ) : ball (0 : Euc d) R ≠ univ := by
  intro h
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Euc d) := inferInstance
  obtain ⟨v, hv⟩ := exists_ne (0 : Euc d)
  set w : Euc d := ((|R| + 1) / ‖v‖) • v with hw
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hwn : ‖w‖ = |R| + 1 := by
    rw [hw, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hvn.ne']
  have := h ▸ mem_univ w
  rw [mem_ball, dist_zero_right, hwn] at this
  linarith [le_abs_self R]

theorem generateFrom_rectSets (hd : 1 ≤ d) :
    (inferInstance : MeasurableSpace (ℝ × Euc d)) = MeasurableSpace.generateFrom (rectSets d) := by
  have hI : MeasurableSpace.generateFrom {S : Set ℝ | ∃ l u, l < u ∧ Ioc l u = S} =
      (inferInstance : MeasurableSpace ℝ) := by rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Ioc]
  have hU : MeasurableSpace.generateFrom {U : Set (Euc d) | IsOpen U ∧ U ≠ univ} =
      (inferInstance : MeasurableSpace (Euc d)) := by
    rw [BorelSpace.measurable_eq (α := Euc d)]
    refine le_antisymm (MeasurableSpace.generateFrom_le fun U hU => MeasurableSpace.measurableSet_generateFrom hU.1)
      (MeasurableSpace.generateFrom_le fun U hU => ?_)
    by_cases hu : U = univ
    · rw [hu]; exact MeasurableSet.univ
    · exact MeasurableSpace.measurableSet_generateFrom ⟨hU, hu⟩
  have hsI : IsCountablySpanning {S : Set ℝ | ∃ l u, l < u ∧ Ioc l u = S} := by
    refine ⟨fun n => Ioc (-(n + 1 : ℝ)) (n + 1), fun n => ⟨_, _, by linarith, rfl⟩, ?_⟩
    refine eq_univ_of_forall fun t => mem_iUnion.mpr ?_
    obtain ⟨n, hn⟩ := exists_nat_ge |t|
    exact ⟨n, by constructor <;> linarith [neg_abs_le t, le_abs_self t]⟩
  have hsU : IsCountablySpanning {U : Set (Euc d) | IsOpen U ∧ U ≠ univ} := by
    refine ⟨fun n => ball (0 : Euc d) (n + 1), fun n => ⟨isOpen_ball, ball_ne_univ hd _⟩, ?_⟩
    refine eq_univ_of_forall fun y => mem_iUnion.mpr ?_
    obtain ⟨n, hn⟩ := exists_nat_ge ‖y‖
    exact ⟨n, by rw [mem_ball, dist_zero_right]; linarith⟩
  exact (generateFrom_eq_prod hI hU hsI hsU).symm

theorem isPiSystem_rectSets : IsPiSystem (rectSets d) := by
  refine IsPiSystem.prod ?_ ?_
  · have := isPiSystem_Ioc (id : ℝ → ℝ) (id : ℝ → ℝ)
    simpa using this
  · rintro U ⟨hU, hUu⟩ V ⟨hV, -⟩ -
    exact ⟨hU.inter hV, fun h => hUu (eq_univ_of_univ_subset (h ▸ inter_subset_left))⟩

/-- `heatMeasure` is finite on rectangles with a bounded open factor. -/
theorem heatMeasure_rect_ne_top [IsLocallyFiniteMeasure ν] (hd : 2 ≤ d) (hν : IsKatoPB ν) (x : Euc d) (n : ℕ)
    (l u R : ℝ) (hR : 0 < R) : heatMeasure ν x n (Ioc l u ×ˢ ball (0 : Euc d) R) ≠ ⊤ := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨-, a', hda', hpow⟩ := hν
  obtain ⟨A, hA0, hdec⟩ := hasDecayBound_restrict (by linarith) hpow (R := R) hR
  set σ := ν.restrict (closedBall (0 : Euc d) R) with hσ
  have : IsFiniteMeasure σ := ⟨by rw [hσ, Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  set α : ℝ := (a' + d - 2) / 2 with hα
  obtain ⟨Cb, hCb0, hCb⟩ := exists_heatTime_le (d := d) (α := α) (by rw [hα]; linarith) (by rw [hα]; linarith) n
  have hatom : ν {x} = 0 := measure_singleton_eq_zero (by linarith) hpow x
  have hR' : MeasurableSet (Ioc l u ×ˢ ball (0 : Euc d) R) := measurableSet_Ioc.prod measurableSet_ball
  rw [← lintegral_indicator_one hR', lintegral_heatMeasure x n (measurable_one.indicator hR')]
  have hk : Measurable fun p : ℝ × Euc d => (Ioc l u ×ˢ ball (0 : Euc d) R).indicator 1 p *
      ENNReal.ofReal (heat p.1 x p.2) := (measurable_one.indicator hR').mul (measurable_heat_uncurry x).ennreal_ofReal
  rw [lintegral_lintegral_swap hk.aemeasurable]
  have hbound : ∀ y, ∫⁻ t in Ioc (0 : ℝ) n, (Ioc l u ×ˢ ball (0 : Euc d) R).indicator 1 (t, y) *
      ENNReal.ofReal (heat t x y) ≤ (closedBall (0 : Euc d) R).indicator (fun _ => 1) y * heatTime 0 n x y := by
    intro y
    by_cases hy : y ∈ closedBall (0 : Euc d) R
    · rw [Set.indicator_of_mem hy, one_mul]
      refine lintegral_mono fun t => mul_le_of_le_one_left bot_le ?_
      by_cases h : (t, y) ∈ Ioc l u ×ˢ ball (0 : Euc d) R <;> simp [h]
    · rw [Set.indicator_of_notMem hy, zero_mul]
      refine le_of_eq (lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun t => ?_))
      have : (t, y) ∉ Ioc l u ×ˢ ball (0 : Euc d) R := fun h => hy (ball_subset_closedBall h.2)
      simp [Set.indicator_of_notMem this]
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hbound)
  have h1 : ∫⁻ y, (closedBall (0 : Euc d) R).indicator (fun _ => (1 : ℝ≥0∞)) y * heatTime 0 n x y ∂ν =
      ∫⁻ y, heatTime 0 n x y ∂σ := by
    rw [hσ, ← lintegral_indicator measurableSet_closedBall]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ closedBall (0 : Euc d) R <;> simp [hy]
  rw [h1]
  have hα0 : 0 ≤ α := by rw [hα]; linarith
  have hαa : α < a' := by rw [hα]; linarith
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal Cb * (ENNReal.ofReal (2 ^ α * A / (1 - 2 ^ (-(a' - α)))) + σ univ))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, measure_ne_top _ _⟩)) ?_
  have hσx : σ {x} = 0 := by
    rw [hσ, Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null inter_subset_left hatom
  calc ∫⁻ y, heatTime 0 n x y ∂σ ≤ ∫⁻ y, ENNReal.ofReal Cb * ENNReal.ofReal (‖x - y‖ ^ (-α)) ∂σ := by
        refine lintegral_mono_ae ?_
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp hσx] with y hy
        rw [← ENNReal.ofReal_mul hCb0]
        exact hCb 0 le_rfl x y (fun h => hy (h ▸ rfl))
    _ = ENNReal.ofReal Cb * ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-α)) ∂σ :=
        lintegral_const_mul _ (measurable_norm_sub_rpow x α).ennreal_ofReal
    _ ≤ _ := by gcongr; exact lintegral_rpow_le_of_hasDecayBound hA0 hdec hα0 hαa x

/-- **The two space-time measures agree.** -/
theorem occMeasure_eq_heatMeasure [IsLocallyFiniteMeasure ν] (hd : 2 ≤ d) (hMk : BMMarkovPlus d)
    (hOcc : BMOccupation d) (hG : GreenBallFacts d) (hν : IsKatoPB ν) (x : Euc d) (n : ℕ) :
    occMeasure ν x n = heatMeasure ν x n := by
  refine (Measure.ext_of_generateFrom_of_iUnion (rectSets d)
    (fun i : ℕ => Ioc (-((i : ℝ) + 1)) ((i : ℝ) + 1) ×ˢ ball (0 : Euc d) ((i : ℝ) + 1))
    (generateFrom_rectSets (by omega)) isPiSystem_rectSets ?_ ?_ ?_ ?_).symm
  · refine eq_univ_of_forall fun p => mem_iUnion.mpr ?_
    obtain ⟨i, hi⟩ := exists_nat_ge (max |p.1| ‖p.2‖)
    refine ⟨i, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · linarith [neg_abs_le p.1, le_max_left |p.1| ‖p.2‖]
    · linarith [le_abs_self p.1, le_max_left |p.1| ‖p.2‖]
    · rw [mem_ball, dist_zero_right]; linarith [le_max_right |p.1| ‖p.2‖]
  · intro i
    exact ⟨_, ⟨_, _, by linarith, rfl⟩, _, ⟨isOpen_ball, ball_ne_univ (by omega) _⟩, rfl⟩
  · intro i
    exact heatMeasure_rect_ne_top hd hν x n _ _ _ (by positivity)
  · rintro s ⟨I, ⟨l, u, -, rfl⟩, U, ⟨hU, hUu⟩, rfl⟩
    exact (occMeasure_rect hd hMk hOcc hG hν x n hU hUu).symm

theorem clockMeasure_Iic_zero [IsLocallyFiniteMeasure ν] {ω : BrownianPath d} (hω : ClockExists ν ω) :
    clockMeasure (pcafClock ν ω) (Iic 0) = 0 := by
  have hm := monotone_pcafClock (ν := ν) ω
  have hfin := ClockExists.pcafClock_ne_top hω
  have hc := continuous_pathReal (ClockExists.continuous_pcafClock hω) hfin
  rw [clockMeasure_eq hm hfin]
  have hz : ∀ t : ℝ, t ≤ 0 → (monotone_pathReal hm hfin).stieltjesFunction t = 0 := fun t ht => by
    rw [stieltjesFunction_apply_of_continuous _ hc]
    unfold pathReal; rw [Real.toNNReal_of_nonpos ht, pcafClock_zero, ENNReal.toReal_zero]
  rw [(monotone_pathReal hm hfin).stieltjesFunction.measure_Iic (l := 0) ?_ 0, hz 0 le_rfl, sub_zero,
    ENNReal.ofReal_zero]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht using (hz t ht).symm

/-- `⨆ₙ ∫_{(0,n]} = ∫_{(0,∞)}`. -/
theorem iSup_setLIntegral_Ioc (μ : Measure ℝ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ⨆ n : ℕ, ∫⁻ t in Ioc (0 : ℝ) n, F t ∂μ = ∫⁻ t in Ioi (0 : ℝ), F t ∂μ := by
  simp_rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioi]
  rw [← lintegral_iSup (fun n => hF.indicator measurableSet_Ioc)]
  · refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem ht]
      obtain ⟨n, hn⟩ := exists_nat_ge t
      exact le_antisymm (iSup_le fun m => Set.indicator_le_self _ _ _)
        (le_iSup_of_le n (by rw [Set.indicator_of_mem (show t ∈ Ioc (0 : ℝ) n from ⟨ht, hn⟩)]))
    · rw [Set.indicator_of_notMem ht]
      exact le_antisymm (iSup_le fun m => by rw [Set.indicator_of_notMem (fun h => ht h.1)]) bot_le
  · intro m n hmn t
    exact Set.indicator_le_indicator_of_subset (Ioc_subset_Ioc_right (by exact_mod_cast hmn)) (fun _ => bot_le) t

/-- **Theorem L2.10(d), the Revuz formula from every start** (prototype `HasRevuzFormula`). -/
theorem hasRevuzFormula_pcafClock_of (hd : 2 ≤ d) (hMk : BMMarkovPlus d) (hOcc : BMOccupation d)
    (hG : GreenBallFacts d) (hν : IsKatoPB ν) : HasRevuzFormula (pcafClock ν) ν := by
  have := hν.1
  intro x η f hη hf
  set h : ℝ × Euc d → ℝ≥0∞ := fun p => η p.1 * f p.2 with hdef
  have hh : Measurable h := (hη.comp measurable_fst).mul (hf.comp measurable_snd)
  set Φ : ℕ → BrownianPath d → ℝ≥0∞ := fun n ω => ∫⁻ t, h (t, ω t.toNNReal) ∂clockKernel ν n ω with hΦ
  have hΦm : ∀ n, Measurable (Φ n) := fun n => by
    refine measurable_lintegral_kernel_of_finite (fun ω => isFiniteMeasure_clockKernelFun n ω) ?_
    exact hh.comp (measurable_snd.prodMk (by fun_prop : Measurable fun p : BrownianPath d × ℝ => p.1 p.2.toNNReal))
  have hΦmono : Monotone Φ := by
    intro m n hmn ω
    simp only [hΦ, clockKernel_apply]
    unfold clockKernelFun
    split_ifs
    · exact lintegral_mono_set (Ioc_subset_Ioc_right (by exact_mod_cast hmn))
    · exact le_rfl
  have hA : ∀ᵐ ω ∂(bm x), ∫⁻ t, η t * f (ω t.toNNReal) ∂clockMeasure (pcafClock ν ω) = ⨆ n, Φ n ω := by
    filter_upwards [ae_clockExists hd hMk hOcc hG hν x] with ω hω
    simp only [hΦ, lintegral_clockKernel _ hω, hdef]
    have hFm : Measurable fun t : ℝ => η t * f (ω t.toNNReal) :=
      hη.mul (hf.comp (ω.continuous.comp continuous_real_toNNReal).measurable)
    rw [iSup_setLIntegral_Ioc (clockMeasure (pcafClock ν ω)) hFm, ← lintegral_add_compl _ measurableSet_Ioi,
      compl_Ioi, setLIntegral_measure_zero _ _ (clockMeasure_Iic_zero hω), add_zero]
  rw [lintegral_congr_ae hA, lintegral_iSup hΦm hΦmono]
  have hC : ∀ n, ∫⁻ ω, Φ n ω ∂(bm x) = ∫⁻ t in Ioc (0 : ℝ) n, η t * ∫⁻ y, f y * ENNReal.ofReal (heat t x y) ∂ν := by
    intro n
    rw [← lintegral_occMeasure x n hh, occMeasure_eq_heatMeasure hd hMk hOcc hG hν x n, lintegral_heatMeasure x n hh]
    refine lintegral_congr fun t => ?_
    simp only [hdef]
    have hfm : Measurable fun y => f y * ENNReal.ofReal (heat t x y) :=
      hf.mul ((measurable_heat_uncurry x).ennreal_ofReal.comp (measurable_const.prodMk measurable_id))
    rw [← lintegral_const_mul _ hfm]
    exact lintegral_congr fun y => by ring
  simp_rw [hC]
  refine iSup_setLIntegral_Ioc _ ?_
  exact hη.mul ((hf.comp measurable_snd).mul (measurable_heat_uncurry x).ennreal_ofReal
    |>.lintegral_prod_right')

end LBMHigherDim.PCAF
