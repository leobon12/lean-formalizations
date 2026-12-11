import GMCTilings.Environment.LBMOccupation
import GMCTilings.Clock.JointMeasurable
import ParameterizedWalk.Coupling.BrownianStep
import ParameterizedWalk.Brownian.SpeedTwo

/-!
# The unkilled occupation measure of the LBM is `g ν` (T5 Lemma 6.1, (6.2) at `λ = 0`, `d ≥ 3`)

`occMeasure ν` is the occupation measure `G ↦ ∫_0^∞ E_0 G(X_t) dt` of the LBM from `0`. For `ν` with the decay condition whose clock
from `0` is a.s. full, `occMeasure ν = ν.withDensity greenK` (`occMeasure_eq`): both are locally finite, hence regular, and they agree
on `C_c(ℝ^d, ℝ≥0)` (`lintegral_occupation_eq`), so the Riesz–Markov uniqueness (`Measure.ext_of_integral_eq_on_compactlySupported_nnreal`)
applies. On the cone's fields (`fullFields`, GST-W9) this gives the occupation identity for every Borel `G ≥ 0`
(`lintegral_occupation_fullFields`) and the start at `0` (`ae_lbmPath_zero_fullFields`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal CompactlySupported

namespace GMCTilings.Environment

open GMCTilings BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric

variable {d : ℕ}

/-- The occupation measure of the LBM of `ν` from `0`, without killing. -/
noncomputable def occMeasure (ν : Measure (Euc d)) : Measure (Euc d) :=
  ((volume.restrict (Ioi (0 : ℝ))).prod (euclideanWienerLaw d)).map
    (fun p : ℝ × BrownianPath d => (lbmPath ν p.2).path p.1.toNNReal)

theorem measurable_lbm_time {ν : Measure (Euc d)} (hX : Measurable (lbmPath ν)) :
    Measurable fun p : ℝ × BrownianPath d => (lbmPath ν p.2).path p.1.toNNReal :=
  measurable_eval_joint.comp ((PathSpace.measurable_path.comp (hX.comp measurable_snd)).prodMk
    (measurable_real_toNNReal.comp measurable_fst))

theorem lintegral_occMeasure {ν : Measure (Euc d)} (hX : Measurable (lbmPath ν)) {G : Euc d → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ y, G y ∂(occMeasure ν) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ w, G ((lbmPath ν w).path t.toNNReal) ∂euclideanWienerLaw d := by
  rw [occMeasure, lintegral_map hG (measurable_lbm_time hX)]
  exact lintegral_prod (fun p : ℝ × BrownianPath d => G ((lbmPath ν p.2).path p.1.toNNReal))
    (hG.comp (measurable_lbm_time hX)).aemeasurable

theorem lintegral_occMeasure' {ν : Measure (Euc d)} (hX : Measurable (lbmPath ν)) {G : Euc d → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ y, G y ∂(occMeasure ν) =
      ∫⁻ w, (∫⁻ t in Ioi (0 : ℝ), G ((lbmPath ν w).path t.toNNReal)) ∂euclideanWienerLaw d := by
  rw [occMeasure, lintegral_map hG (measurable_lbm_time hX)]
  exact lintegral_prod_symm (fun p : ℝ × BrownianPath d => G ((lbmPath ν p.2).path p.1.toNNReal))
    (hG.comp (measurable_lbm_time hX)).aemeasurable

/-- `g ν` is locally finite. -/
theorem isLocallyFiniteMeasure_withDensity_greenK (hd : 3 ≤ d) {δ : ℝ} {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν]
    (hν : IsLocallyDecaying δ ν) : IsLocallyFiniteMeasure (ν.withDensity greenK) := by
  refine ⟨fun x => ⟨ball 0 (‖x‖ + 1), isOpen_ball.mem_nhds ?_, ?_⟩⟩
  · rw [mem_ball_zero_iff]; linarith
  · rw [withDensity_apply _ measurableSet_ball]
    exact lintegral_ball_greenK_lt_top hd hν _

/-- The tent function `(1 - |y - x|)⁺`. -/
noncomputable def tent (x : Euc d) : C_c(Euc d, ℝ≥0) where
  toFun y := (1 - ‖y - x‖).toNNReal
  continuous_toFun := continuous_real_toNNReal.comp (continuous_const.sub ((continuous_id.sub continuous_const).norm))
  hasCompactSupport' := by
    refine HasCompactSupport.intro (isCompact_closedBall x 1) fun y hy => ?_
    rw [mem_closedBall, dist_eq_norm, not_le] at hy
    simp only [Real.toNNReal_eq_zero, tsub_le_iff_right]
    linarith

theorem tent_le_one (x y : Euc d) : (tent x y : ℝ≥0∞) ≤ (ball x 1).indicator 1 y := by
  by_cases hy : y ∈ ball x 1
  · rw [indicator_of_mem hy, Pi.one_apply]
    simp only [tent, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk, ENNReal.coe_le_one_iff]
    rw [Real.toNNReal_le_one]
    linarith [norm_nonneg (y - x)]
  · rw [indicator_of_notMem hy]
    rw [mem_ball, dist_eq_norm, not_lt] at hy
    simp only [tent, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk, nonpos_iff_eq_zero, ENNReal.coe_eq_zero,
      Real.toNNReal_eq_zero, tsub_le_iff_right]
    linarith

theorem indicator_le_two_tent (x y : Euc d) : (ball x (1 / 2)).indicator (1 : Euc d → ℝ≥0∞) y ≤ 2 * (tent x y : ℝ≥0∞) := by
  by_cases hy : y ∈ ball x (1 / 2)
  · rw [indicator_of_mem hy, Pi.one_apply]
    rw [mem_ball, dist_eq_norm] at hy
    simp only [tent, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk]
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by linarith)]
    calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (2 * (1 - ‖y - x‖)) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = 2 * ENNReal.ofReal (1 - ‖y - x‖) := by rw [ENNReal.ofReal_mul (by norm_num)]; simp
  · rw [indicator_of_notMem hy]; exact bot_le

/-- A measure that agrees with a locally finite one on `C_c(ℝ^d, ℝ≥0)` is locally finite. -/
theorem isLocallyFiniteMeasure_of_lintegral_eq {μ ρ : Measure (Euc d)} [IsLocallyFiniteMeasure ρ]
    (h : ∀ f : C_c(Euc d, ℝ≥0), ∫⁻ y, (f y : ℝ≥0∞) ∂μ = ∫⁻ y, (f y : ℝ≥0∞) ∂ρ) : IsLocallyFiniteMeasure μ := by
  refine ⟨fun x => ⟨ball x (1 / 2), ball_mem_nhds x (by norm_num), ?_⟩⟩
  have htm : Measurable fun y => (tent x y : ℝ≥0∞) := (tent x).continuous.measurable.coe_nnreal_ennreal
  calc μ (ball x (1 / 2)) = ∫⁻ y, (ball x (1 / 2)).indicator 1 y ∂μ := (lintegral_indicator_one measurableSet_ball).symm
    _ ≤ ∫⁻ y, 2 * (tent x y : ℝ≥0∞) ∂μ := lintegral_mono fun y => indicator_le_two_tent x y
    _ = 2 * ∫⁻ y, (tent x y : ℝ≥0∞) ∂ρ := by rw [lintegral_const_mul _ htm, h]
    _ ≤ 2 * ∫⁻ y, (ball x 1).indicator 1 y ∂ρ := by gcongr with y; exact tent_le_one x y
    _ = 2 * ρ (ball x 1) := by rw [lintegral_indicator_one measurableSet_ball]
    _ < ⊤ := ENNReal.mul_lt_top (by norm_num) measure_ball_lt_top

/-- **Riesz–Markov uniqueness** for locally finite measures on `ℝ^d`, in `lintegral` form. -/
theorem eq_of_lintegral_eq {μ ρ : Measure (Euc d)} [IsLocallyFiniteMeasure ρ]
    (h : ∀ f : C_c(Euc d, ℝ≥0), ∫⁻ y, (f y : ℝ≥0∞) ∂μ = ∫⁻ y, (f y : ℝ≥0∞) ∂ρ) : μ = ρ := by
  have := isLocallyFiniteMeasure_of_lintegral_eq h
  refine Measure.ext_of_integral_eq_on_compactlySupported_nnreal fun f => ?_
  have hm : AEStronglyMeasurable (fun y => (f y : ℝ)) μ :=
    (NNReal.continuous_coe.comp f.continuous).aestronglyMeasurable
  have hm' : AEStronglyMeasurable (fun y => (f y : ℝ)) ρ :=
    (NNReal.continuous_coe.comp f.continuous).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => NNReal.coe_nonneg _) hm,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => NNReal.coe_nonneg _) hm']
  simp only [ENNReal.ofReal_coe_nnreal]
  rw [h f]

/-- **The occupation measure is `g ν`.** -/
theorem occMeasure_eq (hd : 3 ≤ d) {δ : ℝ} {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] (hν : IsLocallyDecaying δ ν)
    (hfull : ∀ᵐ w ∂euclideanWienerLaw d, ClockExists ν w ∧ IsFullClock (clock ν w)) (hX : Measurable (lbmPath ν)) :
    occMeasure ν = ν.withDensity greenK := by
  have := isLocallyFiniteMeasure_withDensity_greenK hd hν
  refine eq_of_lintegral_eq fun f => ?_
  have hfc : Continuous (f : Euc d → ℝ≥0) := f.continuous
  have hfm : Measurable fun y => (f y : ℝ≥0∞) := hfc.measurable.coe_nnreal_ennreal
  rw [lintegral_occMeasure' hX hfm, lintegral_occupation_eq hd hν hfull hfc f.hasCompactSupport,
    lintegral_withDensity_eq_lintegral_mul _ measurable_greenK hfm]
  rfl

/-- **T5 (6.2) at `λ = 0`, for every Borel `G ≥ 0`**: `∫_0^∞ E_0 G(X_t) dt = ∫ g(0 - y) G(y) ν(dy)`. -/
theorem lintegral_occupation_eq_of_full (hd : 3 ≤ d) {δ : ℝ} {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν]
    (hν : IsLocallyDecaying δ ν) (hfull : ∀ᵐ w ∂euclideanWienerLaw d, ClockExists ν w ∧ IsFullClock (clock ν w))
    (hX : Measurable (lbmPath ν)) {G : Euc d → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ t in Ioi (0 : ℝ), ∫⁻ w, G ((lbmPath ν w).path t.toNNReal) ∂euclideanWienerLaw d =
      ∫⁻ y, greenK (0 - y) * G y ∂ν := by
  rw [← lintegral_occMeasure hX hG, occMeasure_eq hd hν hfull hX,
    lintegral_withDensity_eq_lintegral_mul _ measurable_greenK hG]
  refine lintegral_congr fun y => ?_
  rw [zero_sub, greenK_neg, Pi.mul_apply]

/-- The LBM of a measure whose clock from `0` is a.s. full starts at `0`, a.s. -/
theorem ae_lbmPath_zero_of_full {ν : Measure (Euc d)}
    (hfull : ∀ᵐ w ∂euclideanWienerLaw d, ClockExists ν w ∧ IsFullClock (clock ν w)) :
    ∀ᵐ w ∂euclideanWienerLaw d, (lbmPath ν w).path 0 = 0 := by
  have hstart : ∀ᵐ w ∂euclideanWienerLaw d, w 0 = 0 := by
    filter_upwards [ae_startAt_zero (d := d) 0] with w hw
    simpa [startAt_apply] using hw
  filter_upwards [hfull, hstart] with w hw hw0
  have h0 : hw.2.inv.symm 0 = 0 := by
    have := hw.2.symm_apply 0
    rwa [hw.2.zero] at this
  rw [lbmPath_path_apply hw.2, h0, hw0]

/-! ### The cone's fields -/

/-- What `fullFields` (GST-W9) gives for the LBM. -/
theorem fullFields_props (hd : 3 ≤ d) {β : ℝ} {f : DistRd d} (hf : f ∈ fullFields d β) :
    IsLocallyFiniteMeasure (gmc β f) ∧ IsLocallyDecaying (3 / 4) (gmc β f) ∧
      (∀ᵐ w ∂euclideanWienerLaw d, ClockExists (gmc β f) w ∧ IsFullClock (clock (gmc β f) w)) ∧
      Measurable (lbmPath (gmc β f)) := by
  refine ⟨(gmc_isGMCLimit hf.1.1).1, isLocallyDecaying_of_mem_gmcGood hf.1, ?_, ?_⟩
  · filter_upwards [forall_ae_isFullClock_of_mem_fullFields hd hf 0] with w hw
    rwa [pathFrom_zero] at hw
  · have hpair : Measurable fun w : BrownianPath d => ((f, w) : DistRd d × BrownianPath d) :=
      measurable_const.prodMk measurable_id
    have h := Measurable.comp (g := fun p : DistRd d × BrownianPath d => lbmPath (gmc β p.1) p.2)
      (measurable_lbmPath_gmc β) hpair
    exact h

/-- The cone's field lies in `fullFields`, `P.map h`-a.s. -/
theorem ae_mem_fullFields_map {γ : ℝ} (hγ : InRange d γ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistRd d} (H : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) :
    ∀ᵐ f ∂(P.map h), f ∈ fullFields d (alpha d γ) := by
  have hE : MeasurableSet (fullFields d (alpha d γ)) := measurableSet_fullFields hγ.three_le (alpha d γ)
  have h1 : ∀ᵐ ω ∂P, h ω ∈ fullFields d (alpha d γ) := ae_mem_fullFields_of_type hγ H
  exact (ae_map_iff H.measurable.aemeasurable hE).2 h1

end GMCTilings.Environment
