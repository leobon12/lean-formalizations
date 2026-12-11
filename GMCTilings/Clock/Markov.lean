import GMCTilings.Clock.Exists
import BouRabeeGwynne.BrownianGaussianReference

/-!
# From almost every start to every start (block E; T5 Definition 6.G(i), T7 Lemma 7.8.G)

`refLaw d` is the law of `W_1`, the reference for "almost every start". Every law `x + W_s`, `s > 0`, is absolutely continuous with respect to it (BRG). With the
Markov property of `W` and the additivity of the clock:

* `strictMono_clock_of_ae_refLaw`: if the clock is positive at positive times from almost every start, then it is strictly increasing from every start;
* `tendsto_clock_of_ae_zero`: if the clock diverges from `0`, then it diverges from every start.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

attribute [local irreducible] mollTest

theorem measurable_shiftPath' (s : ℝ≥0) : Measurable (shiftPath (d := d) s) :=
  ContinuousMap.measurable_iff_eval.mpr fun t => (continuous_eval_const (s + t)).measurable

theorem measurable_halfSpeed : Measurable (halfSpeed (d := d)) :=
  ContinuousMap.measurable_iff_eval.mpr fun t => (continuous_eval_const (t / 2)).measurable

theorem measurable_pathFrom_uncurry : Measurable fun p : Euc d × BrownianPath d => pathFrom p.1 p.2 := by
  have : (fun p : Euc d × BrownianPath d => pathFrom p.1 p.2) = fun p => halfSpeed (startAt p.1 p.2) :=
    funext fun p => (halfSpeed_startAt p.1 p.2).symm
  rw [this]
  exact measurable_halfSpeed.comp measurable_startAt_uncurry

theorem measurable_pathFrom (x : Euc d) : Measurable (pathFrom (d := d) x) :=
  measurable_pathFrom_uncurry.comp (measurable_const.prodMk measurable_id)

theorem shiftPath_pathFrom (x : Euc d) (ω : BrownianPath d) (s : ℝ≥0) :
    shiftPath s (pathFrom x ω) = halfSpeed (shiftPath (s / 2) (startAt x ω)) := by
  refine ContinuousMap.ext fun t => ?_
  rw [halfSpeed_apply, shiftPath_apply, shiftPath_apply, startAt_apply, pathFrom_apply]
  congr 2
  rw [mul_add, mul_div_cancel₀ _ two_ne_zero, mul_div_cancel₀ _ two_ne_zero]

/-- **The Markov property of `W` at a fixed time.** -/
theorem lintegral_shift_pathFrom (x : Euc d) (s : ℝ≥0) {F : BrownianPath d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (shiftPath s (pathFrom x ω)) ∂euclideanWienerLaw d =
      ∫⁻ z, ∫⁻ ω', F (pathFrom z ω') ∂euclideanWienerLaw d ∂((euclideanWienerLaw d).map fun ω => x + ω s) := by
  have hτ : IsStoppingTime (speedTwoFiltration d) (fun _ => ((s / 2 : ℝ≥0) : ℝ≥0∞)) :=
    isStoppingTime_const (speedTwoFiltration d) (s / 2)
  have hF' : Measurable (F ∘ halfSpeed) := hF.comp measurable_halfSpeed
  have h := lintegral_mul_shift_startAt hτ (Eventually.of_forall fun _ => ENNReal.coe_ne_top) x
    (g := fun _ => 1) measurable_const hF'
  simp only [one_mul, ENNReal.toNNReal_coe, Function.comp_apply] at h
  have hG : Measurable fun z : Euc d => ∫⁻ ω', F (pathFrom z ω') ∂euclideanWienerLaw d :=
    (hF.comp measurable_pathFrom_uncurry).lintegral_prod_right'
  have hm : Measurable fun ω : BrownianPath d => x + ω s := (by fun_prop : Continuous fun ω : BrownianPath d => x + ω s).measurable
  rw [lintegral_map hG hm]
  simp_rw [shiftPath_pathFrom]
  rw [h]
  refine lintegral_congr fun ω => ?_
  rw [brownianLIntegral]
  simp only [Function.comp_apply, halfSpeed_startAt, startAt_apply]
  rw [mul_div_cancel₀ _ two_ne_zero]

/-- The reference law of the starts: the law of `W_1`. -/
noncomputable def refLaw (d : ℕ) : Measure (Euc d) := (euclideanWienerLaw d).map fun ω => ω 1

theorem isStandard : IsStandardBrownianLaw (euclideanWienerLaw d) := isStandardBrownianLaw_euclideanWienerLaw d

theorem measurable_eval_one : Measurable fun ω : BrownianPath d => ω 1 := (continuous_eval_const (1 : ℝ≥0)).measurable

instance : IsProbabilityMeasure (refLaw d) :=
  (Measure.isProbabilityMeasure_map_iff measurable_eval_one.aemeasurable).mpr inferInstance

/-- The start `0` is `refLaw`-null. -/
theorem ae_refLaw_ne_zero (hd : 1 ≤ d) : ∀ᵐ y ∂refLaw d, y ≠ 0 := by
  have hi : (⟨0, hd⟩ : Fin d) = ⟨0, hd⟩ := rfl
  have hlaw := (isBrownianReal_euclideanWienerLaw (d := d) ⟨0, hd⟩).hasLaw_eval (1 : ℝ≥0)
  have hm : Measurable fun ω : BrownianPath d => ω 1 ⟨0, hd⟩ :=
    (by fun_prop : Continuous fun ω : BrownianPath d => ω 1 ⟨0, hd⟩).measurable
  have hnull : euclideanWienerLaw d {ω : BrownianPath d | ω 1 ⟨0, hd⟩ = 0} = 0 := by
    have hset : {ω : BrownianPath d | ω 1 ⟨0, hd⟩ = 0} = (fun ω : BrownianPath d => ω 1 ⟨0, hd⟩) ⁻¹' {0} := rfl
    rw [hset, ← Measure.map_apply hm (measurableSet_singleton _), hlaw.map_eq]
    rw [Measure.AbsolutelyContinuous.null_mono (gaussianReal_absolutelyContinuous 0 (by norm_num))]
    exact measure_singleton _
  have h1 : ∀ᵐ y ∂refLaw d, y ∉ ({0} : Set (Euc d)) := by
    unfold refLaw
    rw [ae_map_iff measurable_eval_one.aemeasurable (measurableSet_singleton (0 : Euc d)).compl]
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) hnull
    simp only [mem_setOf_eq, not_not, mem_singleton_iff] at hω ⊢
    rw [hω]
    rfl
  simpa using h1

/-- If a measurable path event holds from almost every start, it holds for the path after any positive time, from every start. -/
theorem ae_shift_of_ae_refLaw {E : Set (BrownianPath d)} (hE : MeasurableSet E)
    (h : ∀ᵐ y ∂refLaw d, ∀ᵐ ω ∂euclideanWienerLaw d, pathFrom y ω ∈ E) (x : Euc d) {s : ℝ≥0} (hs : 0 < s) :
    ∀ᵐ ω ∂euclideanWienerLaw d, shiftPath s (pathFrom x ω) ∈ E := by
  have hF : Measurable (Eᶜ.indicator (1 : BrownianPath d → ℝ≥0∞)) := measurable_one.indicator hE.compl
  have hL := lintegral_shift_pathFrom x s hF
  have hac : (euclideanWienerLaw d).map (fun ω => x + ω s) ≪ refLaw d :=
    standardBrownianLaw_translated_eval_absolutelyContinuous isStandard x hs
  have hGm : Measurable fun z : Euc d => ∫⁻ ω', Eᶜ.indicator (1 : BrownianPath d → ℝ≥0∞) (pathFrom z ω') ∂euclideanWienerLaw d :=
    (hF.comp measurable_pathFrom_uncurry).lintegral_prod_right'
  have hzero : ∫⁻ z, ∫⁻ ω', Eᶜ.indicator (1 : BrownianPath d → ℝ≥0∞) (pathFrom z ω') ∂euclideanWienerLaw d
      ∂((euclideanWienerLaw d).map fun ω => x + ω s) = 0 := by
    rw [lintegral_eq_zero_iff hGm]
    refine hac.ae_le ?_
    filter_upwards [h] with z hz
    have hm : Measurable fun ω' => Eᶜ.indicator (1 : BrownianPath d → ℝ≥0∞) (pathFrom z ω') := hF.comp (measurable_pathFrom z)
    rw [Pi.zero_apply, lintegral_eq_zero_iff hm]
    filter_upwards [hz] with ω hω
    exact indicator_of_notMem (by simpa using hω) _
  have hm2 : Measurable fun ω => Eᶜ.indicator (1 : BrownianPath d → ℝ≥0∞) (shiftPath s (pathFrom x ω)) :=
    hF.comp ((measurable_shiftPath' s).comp (measurable_pathFrom x))
  rw [hzero, lintegral_eq_zero_iff hm2] at hL
  filter_upwards [hL] with ω hω
  by_contra hne
  have : Eᶜ.indicator (1 : BrownianPath d → ℝ≥0∞) (shiftPath s (pathFrom x ω)) = 1 := indicator_of_mem hne _
  rw [Pi.zero_apply, this] at hω
  exact one_ne_zero hω

/-- If a measurable path event holds a.s. at time `1` from `0`, then it holds from almost every start. -/
theorem ae_refLaw_of_ae_shift {E : Set (BrownianPath d)} (hE : MeasurableSet E)
    (h : ∀ᵐ ω ∂euclideanWienerLaw d, shiftPath 1 (pathFrom 0 ω) ∈ E) :
    ∀ᵐ y ∂refLaw d, ∀ᵐ ω ∂euclideanWienerLaw d, pathFrom y ω ∈ E := by
  have hF : Measurable (Eᶜ.indicator (1 : BrownianPath d → ℝ≥0∞)) := measurable_one.indicator hE.compl
  have hL := lintegral_shift_pathFrom (0 : Euc d) 1 hF
  have hm2 : Measurable fun ω => Eᶜ.indicator (1 : BrownianPath d → ℝ≥0∞) (shiftPath 1 (pathFrom 0 ω)) :=
    hF.comp ((measurable_shiftPath' 1).comp (measurable_pathFrom 0))
  have hzero : ∫⁻ ω, Eᶜ.indicator (1 : BrownianPath d → ℝ≥0∞) (shiftPath 1 (pathFrom 0 ω)) ∂euclideanWienerLaw d = 0 := by
    rw [lintegral_eq_zero_iff hm2]
    filter_upwards [h] with ω hω
    exact indicator_of_notMem (by simpa using hω) _
  rw [hzero] at hL
  have e : (euclideanWienerLaw d).map (fun ω => (0 : Euc d) + ω 1) = refLaw d := by
    simp only [zero_add]
    rfl
  have hGm : Measurable fun z : Euc d => ∫⁻ ω', Eᶜ.indicator (1 : BrownianPath d → ℝ≥0∞) (pathFrom z ω') ∂euclideanWienerLaw d :=
    (hF.comp measurable_pathFrom_uncurry).lintegral_prod_right'
  rw [e, eq_comm, lintegral_eq_zero_iff hGm] at hL
  filter_upwards [hL] with y hy
  have hy' : ∫⁻ ω', Eᶜ.indicator (1 : BrownianPath d → ℝ≥0∞) (pathFrom y ω') ∂euclideanWienerLaw d = 0 := hy
  have hm : Measurable fun ω' => Eᶜ.indicator (1 : BrownianPath d → ℝ≥0∞) (pathFrom y ω') := hF.comp (measurable_pathFrom y)
  rw [lintegral_eq_zero_iff hm] at hy'
  filter_upwards [hy'] with ω hω
  by_contra hne
  have : Eᶜ.indicator (1 : BrownianPath d → ℝ≥0∞) (pathFrom y ω) = 1 := indicator_of_mem hne _
  rw [Pi.zero_apply, this] at hω
  exact one_ne_zero hω

/-! ### The clock as a measurable function of the path -/

/-- The measurable version of the clock (T5 Lemma 6.F(g)). -/
noncomputable def clockLS (ν : Measure (Euc d)) (w : BrownianPath d) (t : ℝ≥0) : ℝ≥0 :=
  (limsup (fun k : ℕ => ENNReal.ofReal (clockApprox ν ((1 / 2) ^ k) w t)) atTop).toNNReal

theorem ClockExists.clock_eq_clockLS {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {w : BrownianPath d} (h : ClockExists ν w) (t : ℝ≥0) :
    clock ν w t = clockLS ν w t := h.clock_eq_limsup t

theorem measurable_clockApprox_path (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] {ε : ℝ} (hε : 0 < ε) (t : ℝ≥0) :
    Measurable fun w : BrownianPath d => clockApprox ν ε w t :=
  measurable_timeIntegral_path (continuous_mollDens ν hε) t

theorem measurable_clockLS (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] (t : ℝ≥0) :
    Measurable fun w : BrownianPath d => clockLS ν w t :=
  ENNReal.measurable_toNNReal.comp (Measurable.limsup fun k => (measurable_clockApprox_path ν (dyadic_pos k) t).ennreal_ofReal)

section Transfer

variable {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν]

/-- **Strict increase from every start** (T5 Definition 6.G(i), T7 Lemma 7.8.G, its last step). -/
theorem strictMono_clock_of_ae_refLaw (hex : ∀ x : Euc d, ∀ᵐ ω ∂euclideanWienerLaw d, ClockExists ν (pathFrom x ω))
    (hpos : ∀ᵐ y ∂refLaw d, ∀ᵐ ω ∂euclideanWienerLaw d, ∀ q : ℚ, 0 < q → 0 < clock ν (pathFrom y ω) (q : ℝ).toNNReal) (x : Euc d) :
    ∀ᵐ ω ∂euclideanWienerLaw d, StrictMono (clock ν (pathFrom x ω)) := by
  set E : Set (BrownianPath d) := {w | ∀ q : ℚ, 0 < q → 0 < clockLS ν w (q : ℝ).toNNReal} with hE
  have hEm : MeasurableSet E := by
    have : E = ⋂ q : ℚ, {w | 0 < q → 0 < clockLS ν w (q : ℝ).toNNReal} := by
      ext w
      simp [hE]
    rw [this]
    refine MeasurableSet.iInter fun q => ?_
    by_cases hq : 0 < q
    · simpa [hq] using measurableSet_lt measurable_const (measurable_clockLS ν _)
    · simp [hq]
  have hae : ∀ᵐ y ∂refLaw d, ∀ᵐ ω ∂euclideanWienerLaw d, pathFrom y ω ∈ E := by
    filter_upwards [hpos] with y hy
    filter_upwards [hy, hex y] with ω hω hω' q hq
    rw [← hω'.clock_eq_clockLS]
    exact hω q hq
  have hshift : ∀ q : ℚ, 0 < q → ∀ᵐ ω ∂euclideanWienerLaw d, shiftPath (q : ℝ).toNNReal (pathFrom x ω) ∈ E := fun q hq =>
    ae_shift_of_ae_refLaw hEm hae x (by simpa using hq)
  have hall : ∀ᵐ ω ∂euclideanWienerLaw d, ∀ q : ℚ, 0 < q → shiftPath (q : ℝ).toNNReal (pathFrom x ω) ∈ E := by
    rw [ae_all_iff]
    intro q
    by_cases hq : 0 < q
    · filter_upwards [hshift q hq] with ω hω _
      exact hω
    · exact ae_of_all _ fun ω h => absurd h hq
  filter_upwards [hall, hex x] with ω hω hω'
  have hmono := hω'.monotone
  intro a b hab
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn hab'
  obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn hs2
  have hs0 : 0 < s := by
    have : (0 : ℝ) < s := lt_of_le_of_lt a.coe_nonneg hs1
    exact_mod_cast this
  have hst : s < t := by exact_mod_cast ht1
  have hsR : (0 : ℝ) ≤ s := by exact_mod_cast hs0.le
  have htR : (0 : ℝ) ≤ t := by exact_mod_cast (hs0.trans hst).le
  have hsplit : ((t : ℝ)).toNNReal = (s : ℝ).toNNReal + ((t - s : ℚ) : ℝ).toNNReal := by
    rw [← Real.toNNReal_add hsR (by push_cast; linarith)]
    congr 1
    push_cast
    ring
  have hpos1 : 0 < clock ν (shiftPath (s : ℝ).toNNReal (pathFrom x ω)) ((t - s : ℚ) : ℝ).toNNReal := by
    rw [(hω'.shift _).clock_eq_clockLS]
    exact hω s hs0 (t - s) (sub_pos.2 hst)
  have h1 : clock ν (pathFrom x ω) (s : ℝ).toNNReal < clock ν (pathFrom x ω) (t : ℝ).toNNReal := by
    rw [hsplit, hω'.clock_add]
    exact lt_add_of_pos_right _ hpos1
  have h2 : clock ν (pathFrom x ω) a ≤ clock ν (pathFrom x ω) (s : ℝ).toNNReal :=
    hmono ((Real.le_toNNReal_iff_coe_le hsR).2 hs1.le)
  have h3 : clock ν (pathFrom x ω) (t : ℝ).toNNReal ≤ clock ν (pathFrom x ω) b :=
    hmono (Real.toNNReal_le_iff_le_coe.2 ht2.le)
  exact h2.trans_lt (h1.trans_le h3)

/-- **Divergence from every start** (T5 Definition 6.G). -/
theorem tendsto_clock_of_ae_zero (hex : ∀ x : Euc d, ∀ᵐ ω ∂euclideanWienerLaw d, ClockExists ν (pathFrom x ω))
    (h0 : ∀ᵐ ω ∂euclideanWienerLaw d, Tendsto (clock ν (pathFrom 0 ω)) atTop atTop) (x : Euc d) :
    ∀ᵐ ω ∂euclideanWienerLaw d, Tendsto (clock ν (pathFrom x ω)) atTop atTop := by
  set E : Set (BrownianPath d) := {w | ∀ n : ℕ, ∃ m : ℕ, (n : ℝ≥0) ≤ clockLS ν w m} with hE
  have hEm : MeasurableSet E := by
    have : E = ⋂ n : ℕ, ⋃ m : ℕ, {w | (n : ℝ≥0) ≤ clockLS ν w m} := by
      ext w
      simp [hE]
    rw [this]
    exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => measurableSet_le measurable_const (measurable_clockLS ν _)
  have hmemE : ∀ w, ClockExists ν w → (w ∈ E ↔ Tendsto (clock ν w) atTop atTop) := by
    intro w hw
    constructor
    · intro hwE
      refine tendsto_atTop_atTop.2 fun b => ?_
      obtain ⟨n, hn⟩ := exists_nat_ge b
      obtain ⟨m, hm⟩ := hwE n
      refine ⟨(m : ℝ≥0), fun a ha => hn.trans (le_trans ?_ (hw.monotone ha))⟩
      rw [hw.clock_eq_clockLS]
      exact hm
    · intro hT n
      obtain ⟨c, hc⟩ := tendsto_atTop_atTop.1 hT (n : ℝ≥0)
      obtain ⟨m, hm⟩ := exists_nat_ge c
      refine ⟨m, ?_⟩
      rw [← hw.clock_eq_clockLS]
      exact hc _ hm
  have htail : ∀ w, ClockExists ν w → Tendsto (clock ν w) atTop atTop → Tendsto (clock ν (shiftPath 1 w)) atTop atTop := by
    intro w hw hT
    refine tendsto_atTop_atTop.2 fun b => ?_
    obtain ⟨c, hc⟩ := tendsto_atTop_atTop.1 hT (b + clock ν w 1)
    refine ⟨c, fun a ha => ?_⟩
    have h1 := hc (1 + a) (ha.trans (le_add_of_nonneg_left zero_le))
    rw [hw.clock_add] at h1
    have h2 : clock ν w 1 + b ≤ clock ν w 1 + clock ν (shiftPath 1 w) a := by
      rw [add_comm]
      exact h1
    exact le_of_add_le_add_left h2
  have hrefE : ∀ᵐ y ∂refLaw d, ∀ᵐ ω ∂euclideanWienerLaw d, pathFrom y ω ∈ E := by
    refine ae_refLaw_of_ae_shift hEm ?_
    filter_upwards [h0, hex 0] with ω hω hω'
    exact (hmemE _ (hω'.shift 1)).2 (htail _ hω' hω)
  filter_upwards [ae_shift_of_ae_refLaw hEm hrefE x one_pos, hex x] with ω hω hω'
  have hT := (hmemE _ (hω'.shift 1)).1 hω
  refine tendsto_atTop_atTop.2 fun b => ?_
  obtain ⟨c, hc⟩ := tendsto_atTop_atTop.1 hT b
  refine ⟨1 + c, fun a ha => ?_⟩
  have h1 : a = 1 + (a - 1) := by
    rw [add_tsub_cancel_of_le ((le_add_of_nonneg_right zero_le).trans ha)]
  have h2 : c ≤ a - 1 := by
    rw [le_tsub_iff_left ((le_add_of_nonneg_right zero_le).trans ha)]
    exact ha
  rw [h1, hω'.clock_add]
  exact (hc _ h2).trans (le_add_of_nonneg_left zero_le)

end Transfer

end GMCTilings
