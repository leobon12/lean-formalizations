import GMCTilings.GMC.Moll
import GMCTilings.Prototype.Bridges
import ParameterizedWalk.Brownian.PCAFRevuz

/-!
# The mollified clock: deterministic properties (block E)

`mollDens ν ε x = (ν * ρ_ε)(x)`, the integrand of `clockApprox`, and what holds for every path: continuity, monotonicity, the exact additivity
`A^ε_{s+t}(ω) = A^ε_s(ω) + A^ε_t(θ_s ω)` (T5 Lemma 6.F(c)), locality in the measure (T5 Lemma 6.F(b)), the form `∫ f dν` of the clock with `f` continuous and
compactly supported, and the exact scaling (T5 Lemma 6.F(e), T4 (5.j)).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric

variable {d : ℕ}

/-- `(ν * ρ_ε)(x) = ∫ ρ_ε(x - y) ν(dy)`. -/
noncomputable def mollDens (ν : Measure (Euc d)) (ε : ℝ) (x : Euc d) : ℝ := ∫ y, mollTest ε x y ∂ν

theorem clockApprox_eq_timeIntegral (ν : Measure (Euc d)) (ε : ℝ) (ω : BrownianPath d) (t : ℝ≥0) :
    clockApprox ν ε ω t = timeIntegral (fun u => mollDens ν ε (ω u)) t := rfl

theorem continuous_mollTest_uncurry {ε : ℝ} (hε : 0 < ε) : Continuous fun p : Euc d × Euc d => mollTest ε p.1 p.2 := by
  have e : (fun p : Euc d × Euc d => mollTest ε p.1 p.2) = fun p => (ε ^ d)⁻¹ * rhoM d (ε⁻¹ • (p.2 - p.1)) := by
    funext p
    exact mollTest_apply_eq hε p.1 p.2
  rw [e]
  exact continuous_const.mul (continuous_rhoM.comp (by fun_prop))

theorem exists_mollTest_le {ε : ℝ} (hε : 0 < ε) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x y : Euc d, mollTest ε x y ≤ M := by
  obtain ⟨M, hM⟩ := (continuous_rhoM (d := d)).bounded_above_of_compact_support (rhoM d).hasCompactSupport
  refine ⟨(ε ^ d)⁻¹ * M, mul_nonneg (by positivity) ((norm_nonneg _).trans (hM 0)), fun x y => ?_⟩
  rw [mollTest_apply_eq hε]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (le_abs_self _).trans (hM _)

theorem mollDens_nonneg {ε : ℝ} (hε : 0 < ε) (ν : Measure (Euc d)) (x : Euc d) : 0 ≤ mollDens ν ε x :=
  integral_nonneg fun y => mollTest_nonneg hε x y

theorem integrable_mollTest_measure (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] (ε : ℝ) (x : Euc d) :
    Integrable (mollTest ε x) ν :=
  (mollTest ε x).continuous.integrable_of_hasCompactSupport (mollTest ε x).hasCompactSupport

theorem continuous_mollDens (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] {ε : ℝ} (hε : 0 < ε) : Continuous (mollDens ν ε) := by
  obtain ⟨M, hM0, hM⟩ := exists_mollTest_le (d := d) hε
  rw [continuous_iff_continuousAt]
  intro x₀
  have hK : ν (closedBall x₀ (1 + ε)) < ⊤ := (isCompact_closedBall _ _).measure_lt_top
  refine continuousAt_of_dominated (bound := (closedBall x₀ (1 + ε)).indicator fun _ => M) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x =>
      ((continuous_mollTest_uncurry hε).comp (Continuous.prodMk_right x)).aestronglyMeasurable
  · filter_upwards [ball_mem_nhds x₀ one_pos] with x hx
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_of_nonneg (mollTest_nonneg hε x y)]
    by_cases hy : y ∈ closedBall x₀ (1 + ε)
    · rw [indicator_of_mem hy]
      exact hM x y
    · rw [indicator_of_notMem hy, mollTest_eq_zero hε]
      rw [mem_closedBall, not_le, dist_eq_norm] at hy
      rw [mem_ball, dist_eq_norm] at hx
      have := norm_sub_le_norm_sub_add_norm_sub y x₀ x
      have h2 : ‖y - x₀‖ ≤ ‖y - x‖ + ‖x - x₀‖ := by
        simpa using norm_add_le (y - x) (x - x₀)
      linarith
  · rw [integrable_indicator_iff measurableSet_closedBall]
    exact integrableOn_const hK.ne
  · exact Eventually.of_forall fun y =>
      ((continuous_mollTest_uncurry hε).comp (Continuous.prodMk_left y)).continuousAt

/-- `ν * ρ_ε` at `x` only sees `ν` on `B(x, ε)`. -/
theorem mollDens_restrict {ε : ℝ} (hε : 0 < ε) (ν : Measure (Euc d)) {x : Euc d} {D : Set (Euc d)} (_hD : MeasurableSet D)
    (hsub : ball x ε ⊆ D) : mollDens (ν.restrict D) ε x = mollDens ν ε x := by
  unfold mollDens
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => mollTest_eq_zero hε ?_
  by_contra hlt
  rw [not_le] at hlt
  exact hy (hsub (by rw [mem_ball, dist_eq_norm]; exact hlt))

theorem mollDens_smul (c : ℝ≥0∞) (ν : Measure (Euc d)) (ε : ℝ) (x : Euc d) :
    mollDens (c • ν) ε x = c.toReal * mollDens ν ε x := by
  unfold mollDens
  rw [integral_smul_measure, smul_eq_mul]

theorem continuous_mollDens_comp (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] {ε : ℝ} (hε : 0 < ε) (ω : BrownianPath d) :
    Continuous fun u : ℝ≥0 => mollDens ν ε (ω u) :=
  (continuous_mollDens ν hε).comp ω.continuous

section Path

variable (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] {ε : ℝ} (hε : 0 < ε) (ω : BrownianPath d)
include hε

theorem clockApprox_nonneg (t : ℝ≥0) : 0 ≤ clockApprox ν ε ω t :=
  intervalIntegral.integral_nonneg (NNReal.coe_nonneg _) fun _ _ => mollDens_nonneg hε _ _

theorem monotone_clockApprox : Monotone (clockApprox ν ε ω) := fun _ _ hst =>
  timeIntegral_mono_time (continuous_mollDens_comp ν hε ω) (fun _ => mollDens_nonneg hε _ _) hst

theorem continuous_clockApprox : Continuous (clockApprox ν ε ω) :=
  continuous_timeIntegral (continuous_mollDens_comp ν hε ω)

/-- The exact additivity. -/
theorem clockApprox_add (s t : ℝ≥0) :
    clockApprox ν ε ω (s + t) = clockApprox ν ε ω s + clockApprox ν ε (shiftPath s ω) t :=
  timeIntegral_path_add (continuous_mollDens ν hε) ω s t

omit [IsLocallyFiniteMeasure ν] hε in
@[simp] theorem clockApprox_zero : clockApprox ν ε ω 0 = 0 := by simp [clockApprox]

omit [IsLocallyFiniteMeasure ν] in
/-- Locality in the path. -/
theorem clockApprox_congr {ω' : BrownianPath d} {t : ℝ≥0} (h : ∀ u ≤ t, ω u = ω' u) :
    clockApprox ν ε ω t = clockApprox ν ε ω' t := by
  simp only [clockApprox_eq_timeIntegral]
  exact timeIntegral_congr fun u hu => by rw [h u hu]

omit [IsLocallyFiniteMeasure ν] hε in
/-- Locality in the measure. -/
theorem clockApprox_congr_measure {ν' : Measure (Euc d)} {t : ℝ≥0} (h : ∀ u ≤ t, mollDens ν ε (ω u) = mollDens ν' ε (ω u)) :
    clockApprox ν ε ω t = clockApprox ν' ε ω t := by
  simp only [clockApprox_eq_timeIntegral]
  exact timeIntegral_congr h

end Path

/-! ### The clock as an integral against `ν` -/

/-- `f(y) = ∫_0^t ρ_ε(ω_u - y) du`. -/
noncomputable def pathKernel (ε : ℝ) (ω : BrownianPath d) (t : ℝ≥0) (y : Euc d) : ℝ :=
  ∫ u in (0 : ℝ)..t, mollTest ε (ω u.toNNReal) y

theorem continuous_mollTest_path {ε : ℝ} (hε : 0 < ε) (ω : BrownianPath d) :
    Continuous fun p : ℝ × Euc d => mollTest ε (ω p.1.toNNReal) p.2 := by
  have e : (fun p : ℝ × Euc d => mollTest ε (ω p.1.toNNReal) p.2) =
      fun p => (ε ^ d)⁻¹ * rhoM d (ε⁻¹ • (p.2 - ω p.1.toNNReal)) := by
    funext p
    exact mollTest_apply_eq hε _ _
  rw [e]
  have h : Continuous fun p : ℝ × Euc d => ω p.1.toNNReal := ω.continuous.comp (continuous_real_toNNReal.comp continuous_fst)
  exact continuous_const.mul (continuous_rhoM.comp ((continuous_snd.sub h).const_smul ε⁻¹))

theorem continuous_pathKernel {ε : ℝ} (hε : 0 < ε) (ω : BrownianPath d) (t : ℝ≥0) : Continuous (pathKernel ε ω t) := by
  have e : Function.uncurry (fun (y : Euc d) (u : ℝ) => mollTest ε (ω u.toNNReal) y) =
      fun p : Euc d × ℝ => (ε ^ d)⁻¹ * rhoM d (ε⁻¹ • (p.1 - ω p.2.toNNReal)) := by
    funext p
    exact mollTest_apply_eq hε _ _
  have h : Continuous (Function.uncurry fun (y : Euc d) (u : ℝ) => mollTest ε (ω u.toNNReal) y) := by
    rw [e]
    have h' : Continuous fun p : Euc d × ℝ => ω p.2.toNNReal := ω.continuous.comp (continuous_real_toNNReal.comp continuous_snd)
    exact continuous_const.mul (continuous_rhoM.comp ((continuous_fst.sub h').const_smul ε⁻¹))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h 0 t

theorem pathKernel_nonneg {ε : ℝ} (hε : 0 < ε) (ω : BrownianPath d) (t : ℝ≥0) (y : Euc d) : 0 ≤ pathKernel ε ω t y :=
  intervalIntegral.integral_nonneg (NNReal.coe_nonneg _) fun _ _ => mollTest_nonneg hε _ _

/-- The compact set carrying `pathKernel`. -/
def pathNbhd (ε : ℝ) (ω : BrownianPath d) (t : ℝ≥0) : Set (Euc d) := cthickening ε (ω '' Set.Iic t)

theorem isCompact_image_Iic (ω : BrownianPath d) (t : ℝ≥0) : IsCompact (ω '' Set.Iic t) := by
  have : Set.Iic t = Set.Icc 0 t := by
    ext u
    simp [zero_le]
  rw [this]
  exact isCompact_Icc.image ω.continuous

theorem isCompact_pathNbhd (ε : ℝ) (ω : BrownianPath d) (t : ℝ≥0) : IsCompact (pathNbhd ε ω t) :=
  (isCompact_image_Iic ω t).cthickening

theorem pathKernel_eq_zero {ε : ℝ} (hε : 0 < ε) (ω : BrownianPath d) (t : ℝ≥0) {y : Euc d} (hy : y ∉ pathNbhd ε ω t) :
    pathKernel ε ω t y = 0 := by
  unfold pathKernel
  refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun u hu => mollTest_eq_zero hε ?_)
  rw [uIoc_of_le (NNReal.coe_nonneg _)] at hu
  have hmem : ω u.toNNReal ∈ ω '' Set.Iic t := ⟨u.toNNReal, Real.toNNReal_le_iff_le_coe.2 hu.2, rfl⟩
  by_contra hlt
  rw [not_le] at hlt
  refine hy (mem_cthickening_of_dist_le y _ ε _ hmem ?_)
  rw [dist_eq_norm]
  exact hlt.le

theorem hasCompactSupport_pathKernel {ε : ℝ} (hε : 0 < ε) (ω : BrownianPath d) (t : ℝ≥0) : HasCompactSupport (pathKernel ε ω t) :=
  HasCompactSupport.intro (isCompact_pathNbhd ε ω t) fun _ hy => pathKernel_eq_zero hε ω t hy

/-- **The clock as `∫ f dν`.** -/
theorem clockApprox_eq_integral_pathKernel (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] {ε : ℝ} (hε : 0 < ε) (ω : BrownianPath d)
    (t : ℝ≥0) : clockApprox ν ε ω t = ∫ y, pathKernel ε ω t y ∂ν := by
  have hc := continuous_mollTest_path hε ω
  set K := pathNbhd ε ω t with hK
  have hKc : IsCompact K := isCompact_pathNbhd ε ω t
  obtain ⟨M, hM0, hM⟩ := exists_mollTest_le (d := d) hε
  have hzero : ∀ u ∈ Set.Ioc (0 : ℝ) t, ∀ y ∉ K, mollTest ε (ω u.toNNReal) y = 0 := by
    intro u hu y hy
    refine mollTest_eq_zero hε ?_
    have hmem : ω u.toNNReal ∈ ω '' Set.Iic t := ⟨u.toNNReal, Real.toNNReal_le_iff_le_coe.2 hu.2, rfl⟩
    by_contra hlt
    rw [not_le] at hlt
    refine hy (mem_cthickening_of_dist_le y _ ε _ hmem ?_)
    rw [dist_eq_norm]
    exact hlt.le
  have hint : Integrable (Function.uncurry fun (u : ℝ) (y : Euc d) => mollTest ε (ω u.toNNReal) y)
      ((volume.restrict (Set.Ioc (0 : ℝ) t)).prod ν) := by
    have hdom : Integrable (fun p : ℝ × Euc d => (K.indicator fun _ => M) p.2)
        ((volume.restrict (Set.Ioc (0 : ℝ) t)).prod ν) := by
      refine Integrable.comp_snd (ν := ν) ?_ (volume.restrict (Set.Ioc (0 : ℝ) t))
      rw [integrable_indicator_iff hKc.measurableSet]
      exact integrableOn_const hKc.measure_lt_top.ne
    refine hdom.mono' hc.aestronglyMeasurable ?_
    have hmem : ∀ᵐ p ∂((volume.restrict (Set.Ioc (0 : ℝ) t)).prod ν), p.1 ∈ Set.Ioc (0 : ℝ) t := by
      have : ∀ᵐ u ∂(volume.restrict (Set.Ioc (0 : ℝ) t)), u ∈ Set.Ioc (0 : ℝ) t := ae_restrict_mem measurableSet_Ioc
      exact Measure.quasiMeasurePreserving_fst.ae this
    filter_upwards [hmem] with p hp
    simp only [Function.uncurry]
    rw [Real.norm_of_nonneg (mollTest_nonneg hε _ _)]
    by_cases hy : p.2 ∈ K
    · rw [indicator_of_mem hy]
      exact hM _ _
    · rw [indicator_of_notMem hy, hzero p.1 hp p.2 hy]
  have hswap := integral_integral_swap (f := fun (u : ℝ) (y : Euc d) => mollTest ε (ω u.toNNReal) y) hint
  simp only [clockApprox, pathKernel, intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
  exact hswap

/-! ### Scaling -/

/-- `S_{z,r} ν = r^{2-d} ν(z + r ·)`: the pushforward under `x ↦ r⁻¹ (x - z)`, with the factor. -/
noncomputable def scaleMeasure (z : Euc d) (r : ℝ) (ν : Measure (Euc d)) : Measure (Euc d) :=
  ENNReal.ofReal (r ^ (2 - (d : ℝ))) • ν.map fun x => r⁻¹ • (x - z)

/-- `B' = r⁻¹ (B_{r²·} - z)`. -/
noncomputable def scalePath (z : Euc d) (r : ℝ≥0) (ω : BrownianPath d) : BrownianPath d where
  toFun t := (r : ℝ)⁻¹ • (ω (r ^ 2 * t) - z)
  continuous_toFun := by
    have h : Continuous fun t : ℝ≥0 => ω (r ^ 2 * t) := ω.continuous.comp (continuous_const.mul continuous_id)
    exact (h.sub continuous_const).const_smul ((r : ℝ)⁻¹)

@[simp] theorem scalePath_apply (z : Euc d) (r : ℝ≥0) (ω : BrownianPath d) (t : ℝ≥0) :
    scalePath z r ω t = (r : ℝ)⁻¹ • (ω (r ^ 2 * t) - z) := rfl

theorem mollTest_scale {r : ℝ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) (z x y : Euc d) :
    mollTest ε (r⁻¹ • (x - z)) (r⁻¹ • (y - z)) = r ^ d * mollTest (r * ε) x y := by
  rw [mollTest_apply_eq hε, mollTest_apply_eq (mul_pos hr hε)]
  have e : ε⁻¹ • (r⁻¹ • (y - z) - r⁻¹ • (x - z)) = (r * ε)⁻¹ • (y - x) := by
    rw [← smul_sub, smul_smul, mul_inv, mul_comm ε⁻¹ r⁻¹]
    congr 1
    abel
  rw [e, mul_pow, mul_inv]
  have : r ^ d ≠ 0 := by positivity
  field_simp

/-- `(S_{z,r} ν)_ε(w) = r² ν_{rε}(z + r w)` (T5, proof of Lemma 6.F(e)). -/
theorem mollDens_scaleMeasure (ν : Measure (Euc d)) {r : ℝ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) (z x : Euc d) :
    mollDens (scaleMeasure z r ν) ε (r⁻¹ • (x - z)) = r ^ 2 * mollDens ν (r * ε) x := by
  have hm : Measurable fun y : Euc d => r⁻¹ • (y - z) := by fun_prop
  have hci : Continuous fun y : Euc d => mollTest ε (r⁻¹ • (x - z)) y := (mollTest ε _).continuous
  unfold mollDens scaleMeasure
  rw [integral_smul_measure, integral_map hm.aemeasurable hci.aestronglyMeasurable]
  simp_rw [mollTest_scale hr hε]
  rw [integral_const_mul, smul_eq_mul, ENNReal.toReal_ofReal (by positivity), ← mul_assoc]
  congr 1
  rw [← Real.rpow_natCast r d, ← Real.rpow_add hr, ← Real.rpow_natCast r 2]
  congr 1
  push_cast
  ring

/-- `A^ε_t[S_{z,r} ν](B') = A^{rε}_{r²t}[ν](B)`, for every path (T5, proof of Lemma 6.F(e)). -/
theorem clockApprox_scale (ν : Measure (Euc d)) {r : ℝ≥0} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) (z : Euc d)
    (ω : BrownianPath d) (t : ℝ≥0) :
    clockApprox (scaleMeasure z r ν) ε (scalePath z r ω) t = clockApprox ν (r * ε) ω (r ^ 2 * t) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hval : ∀ u : ℝ, 0 ≤ u → (r : ℝ) ^ 2 * mollDens ν (r * ε) (ω ((r ^ 2 * u.toNNReal))) =
      (r : ℝ) ^ 2 * mollDens ν (r * ε) (ω ((r : ℝ) ^ 2 * u).toNNReal) := by
    intro u hu
    congr 3
    apply NNReal.eq
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hu, Real.coe_toNNReal _ (by positivity)]
    push_cast
    rfl
  simp only [clockApprox]
  have h1 : ∀ u : ℝ, ∫ y, mollTest ε (scalePath z r ω u.toNNReal) y ∂(scaleMeasure z r ν) =
      (r : ℝ) ^ 2 * mollDens ν (r * ε) (ω (r ^ 2 * u.toNNReal)) := fun u => by
    have := mollDens_scaleMeasure ν hr' hε z (ω (r ^ 2 * u.toNNReal))
    simpa [mollDens, scalePath_apply] using this
  simp_rw [h1]
  have h2 := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := t)
    (fun v => mollDens ν (r * ε) (ω v.toNNReal)) (c := (r : ℝ) ^ 2) (by positivity)
  rw [mul_zero] at h2
  push_cast
  have h3 : ∫ u in (0 : ℝ)..t, (r : ℝ) ^ 2 * mollDens ν (r * ε) (ω (r ^ 2 * u.toNNReal)) =
      (r : ℝ) ^ 2 * ∫ u in (0 : ℝ)..t, mollDens ν (r * ε) (ω ((r : ℝ) ^ 2 * u).toNNReal) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (NNReal.coe_nonneg t)] at hu
    exact hval u hu.1
  rw [h3, h2, smul_eq_mul]
  have : (r : ℝ) ^ 2 ≠ 0 := by positivity
  field_simp
  rfl

end GMCTilings
