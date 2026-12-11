import GMCTilings.Rerooting.Campbell
import ParameterizedWalk.Coupling.ExitPolarity
import BouRabeeGwynne.BrownianExitReference
import GMCTilings.GMC.ConeInputs
import GMCTilings.Clock.Input

/-!
# Points are polar for Brownian motion in `d ≥ 2` (block F)

`BMPolarInput`, from PW's Dynkin formula at the exit time (`dynkin_formula_exit_top`) and the superharmonic barrier `-log |y|`
(PW's `barrierProfile 0`), as in PW's `exit_null_of_barrier`:

* `measure_hit_before_exit`: from `x ≠ 0`, the Brownian motion does not hit `0` before leaving `B(0, R)`;
* `measure_hit`: from `x ≠ 0` it never hits `0`;
* `ae_ne_zero`: the standard Brownian motion does not return to `0` (Markov property at deterministic times, `standardBrownianLaw_map_eval_shift`);
* `bmPolarInput`, and `rerootingInput : RerootingInput`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal Laplacian

namespace GMCTilings
namespace Rerooting

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- The barrier `-log |y|`. -/
noncomputable def logBarrier (y : Euc d) : ℝ := barrierProfile 0 (‖y - 0‖ ^ 2)

theorem logBarrier_eq (y : Euc d) : logBarrier y = -Real.log ‖y‖ := by
  simp only [logBarrier, barrierProfile, sub_zero, zero_mul, Real.log_pow]
  push_cast
  ring

theorem measurable_logBarrier : Measurable (logBarrier (d := d)) := by
  have : (logBarrier (d := d)) = fun y => -Real.log ‖y‖ := funext logBarrier_eq
  rw [this]
  exact (Real.measurable_log.comp measurable_norm).neg

theorem contDiffOn_logBarrier : ContDiffOn ℝ 2 (logBarrier (d := d)) {y | y ≠ 0} := by
  have hF : ContDiffOn ℝ 2 (fun z : Euc d => ‖z - 0‖ ^ 2) {y | y ≠ 0} := ((contDiff_id.sub contDiff_const).norm_sq ℝ).contDiffOn
  refine (contDiffOn_barrierProfile 0).comp hF fun y hy => ?_
  have hy' : y ≠ 0 := hy
  show 0 < ‖y - 0‖ ^ 2
  rw [sub_zero]
  exact pow_pos (norm_pos_iff.2 hy') 2

/-- `Δ(-log |y|) = (2 - d) / |y|² ≤ 0`. -/
theorem laplacian_logBarrier_nonpos (hd : 2 ≤ d) {y : Euc d} (hy : y ≠ 0) : Δ (logBarrier (d := d)) y ≤ 0 := by
  have hF : ContDiffOn ℝ 2 (fun z : Euc d => ‖z - 0‖ ^ 2) {y | y ≠ 0} := ((contDiff_id.sub contDiff_const).norm_sq ℝ).contDiffOn
  have hmaps : MapsTo (fun z : Euc d => ‖z - 0‖ ^ 2) {y | y ≠ 0} (Ioi 0) := fun z hz => by
    have hz' : z ≠ 0 := hz
    show 0 < ‖z - 0‖ ^ 2
    rw [sub_zero]
    exact pow_pos (norm_pos_iff.2 hz') 2
  have h := laplacian_comp_real (W := {y : Euc d | y ≠ 0}) isOpen_ne hF isOpen_Ioi (contDiffOn_barrierProfile 0) hmaps (x := y) hy
  have hlog : (fun z : Euc d => barrierProfile 0 (‖z - 0‖ ^ 2)) = logBarrier := rfl
  rw [hlog] at h
  rw [h, gradient_eq_of_hasFDerivAt (hasFDerivAt_norm_sub_sq 0 y), laplacian_norm_sub_sq]
  have ht : 0 < ‖y - 0‖ ^ 2 := by rw [sub_zero]; exact pow_pos (norm_pos_iff.2 hy) 2
  rw [deriv_deriv_barrierProfile 0 ht, deriv_barrierProfile 0 ht, norm_smul, sub_zero]
  rw [sub_zero] at ht
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set t := ‖y‖ ^ 2 with htdef
  have hn : ‖(2 : ℝ)‖ = 2 := by norm_num
  rw [hn, mul_pow, ← htdef]
  simp only [zero_div, sub_zero, add_zero]
  have e : 1 / (2 * t ^ 2) * (2 ^ 2 * t) + -(1 / (2 * t)) * (2 * d) = (2 - d) / t := by
    field_simp
    ring
  rw [e]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) ht.le

/-- **From `x ≠ 0`, the Brownian motion does not hit `0` before leaving `B(0, R)`.** The bound `log(R/|x|) / log(R/r)`, for each `r < |x|`,
from Dynkin's formula on `B(0, R) ∩ {|y| > r}` and Markov's inequality. -/
theorem measure_hit_before_exit (hd : 2 ≤ d) {x : Euc d} (hx0 : x ≠ 0) {R : ℝ} (hxR : ‖x‖ < R) :
    euclideanWienerLaw d {ω | ∃ s : ℝ≥0, (s : ℝ≥0∞) < pathExitTime (ball 0 R) (startAt x ω) ∧ startAt x ω s = 0} = 0 := by
  have hd1 : 1 ≤ d := by omega
  set E := {ω | ∃ s : ℝ≥0, (s : ℝ≥0∞) < pathExitTime (ball (0 : Euc d) R) (startAt x ω) ∧ startAt x ω s = 0} with hE
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hR : 0 < R := hxpos.trans hxR
  have hbound : ∀ r : ℝ, 0 < r → r < ‖x‖ →
      euclideanWienerLaw d E ≤ ENNReal.ofReal (Real.log R - Real.log ‖x‖) / ENNReal.ofReal (Real.log R - Real.log r) := by
    intro r hr hrx
    set U : Set (Euc d) := ball 0 R ∩ {y | r < ‖y‖} with hU
    have hUo : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const continuous_norm)
    have hUb : Bornology.IsBounded U := isBounded_ball.subset inter_subset_left
    have hxU : x ∈ U := ⟨mem_ball_zero_iff.2 hxR, hrx⟩
    set W : Set (Euc d) := {y | r / 2 < ‖y‖} with hW
    have hWo : IsOpen W := isOpen_lt continuous_const continuous_norm
    have hclU : closure U ⊆ closedBall 0 R ∩ {y | r ≤ ‖y‖} :=
      closure_minimal (fun y hy => ⟨ball_subset_closedBall hy.1, (show r ≤ ‖y‖ from le_of_lt hy.2)⟩)
        (isClosed_closedBall.inter (isClosed_le continuous_const continuous_norm))
    have hUW : closure U ⊆ W := fun y hy => by
      have := (hclU hy).2
      change r / 2 < ‖y‖
      change r ≤ ‖y‖ at this
      linarith
    have hWne : W ⊆ {y | y ≠ 0} := fun y hy => by
      change r / 2 < ‖y‖ at hy
      change y ≠ 0
      intro h
      rw [h, norm_zero] at hy
      linarith
    have hdyn := dynkin_formula_exit_top (U := U) (W := W) (φ := logBarrier) hd1 hUo hUb hWo hUW (contDiffOn_logBarrier.mono hWne) hxU
    -- the time integral is nonpositive
    have hti : ∫ ω, timeIntegral (fun u => Δ (logBarrier (d := d)) (startAt x ω u)) (pathExitTime U (startAt x ω)).toNNReal ∂euclideanWienerLaw d ≤ 0 := by
      refine integral_nonpos_of_ae ?_
      filter_upwards [ae_forall_le_exit_mem_closure (x := x) hUo hxU] with ω hω
      suffices hneg : 0 ≤ ∫ s in (0 : ℝ)..((pathExitTime U (startAt x ω)).toNNReal : ℝ), -(Δ (logBarrier (d := d)) (startAt x ω (Real.toNNReal s))) by
        rw [intervalIntegral.integral_neg] at hneg
        exact neg_nonneg.mp hneg
      refine intervalIntegral.integral_nonneg NNReal.zero_le_coe fun s hs => ?_
      refine neg_nonneg.mpr (laplacian_logBarrier_nonpos hd (hWne (hUW (hω _ ?_))))
      have hle : Real.toNNReal s ≤ (pathExitTime U (startAt x ω)).toNNReal := Real.toNNReal_le_iff_le_coe.mpr hs.2
      exact (ENNReal.coe_le_coe.mpr hle).trans ENNReal.coe_toNNReal_le_self
    -- the position at the exit time from `U`
    have hτ := isStoppingTime_pathExitTime hUo x
    have hBm : Measurable fun ω : BrownianPath d => startAt x ω (pathExitTime U (startAt x ω)).toNNReal :=
      (measurable_startAt_stopping hτ x).mono hτ.measurableSpace_le le_rfl
    have hfront := ae_startAt_exit_mem_frontier hd1 hUo hUb hxU
    have hcpt : IsCompact (closure U) := hUb.isCompact_closure
    have hVcont : ContinuousOn (logBarrier (d := d)) (closure U) := (contDiffOn_logBarrier.continuousOn).mono (hUW.trans hWne)
    obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn hVcont
    have hint : Integrable (fun ω : BrownianPath d => logBarrier (startAt x ω (pathExitTime U (startAt x ω)).toNNReal)) (euclideanWienerLaw d) := by
      refine (integrable_const M).mono' (measurable_logBarrier.comp hBm).aestronglyMeasurable ?_
      filter_upwards [hfront] with ω hω
      exact hM _ (frontier_subset_closure hω)
    -- Markov's inequality for `log R - log |B|`
    set f : BrownianPath d → ℝ≥0∞ := fun ω => ENNReal.ofReal (logBarrier (startAt x ω (pathExitTime U (startAt x ω)).toNNReal) + Real.log R) with hf
    have hfm : Measurable f := ((measurable_logBarrier.comp hBm).add_const _).ennreal_ofReal
    have hlint : ∫⁻ ω, f ω ∂euclideanWienerLaw d ≤ ENNReal.ofReal (Real.log R - Real.log ‖x‖) := by
      have hnn : 0 ≤ᵐ[euclideanWienerLaw d] fun ω => logBarrier (startAt x ω (pathExitTime U (startAt x ω)).toNNReal) + Real.log R := by
        filter_upwards [hfront] with ω hω
        have hcl := hclU (frontier_subset_closure hω)
        have h1 : r ≤ ‖startAt x ω (pathExitTime U (startAt x ω)).toNNReal‖ := hcl.2
        have h2 : ‖startAt x ω (pathExitTime U (startAt x ω)).toNNReal‖ ≤ R := mem_closedBall_zero_iff.1 hcl.1
        show 0 ≤ logBarrier _ + Real.log R
        rw [logBarrier_eq]
        have := Real.log_le_log (hr.trans_le h1) h2
        linarith
      have hint2 : Integrable (fun ω : BrownianPath d => logBarrier (startAt x ω (pathExitTime U (startAt x ω)).toNNReal) + Real.log R) (euclideanWienerLaw d) :=
        hint.add (integrable_const _)
      rw [hf, ← ofReal_integral_eq_lintegral_ofReal hint2 hnn, integral_add hint (integrable_const _), hdyn]
      refine ENNReal.ofReal_le_ofReal ?_
      have : IsProbabilityMeasure (euclideanWienerLaw d) := (isStandardBrownianLaw_euclideanWienerLaw d).1
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      rw [logBarrier_eq]
      linarith
    have hε0 : 0 < Real.log R - Real.log r := by
      have := Real.log_lt_log hr (hrx.trans hxR)
      linarith
    have hsub : E ≤ᵐ[euclideanWienerLaw d] {ω | ENNReal.ofReal (Real.log R - Real.log r) ≤ f ω} := by
      filter_upwards [hfront] with ω hω hωE
      obtain ⟨s, hsT, hs0⟩ := hωE
      set τ := pathExitTime U (startAt x ω) with hτdef
      have hτs : τ ≤ s := by
        refine continuousExitTime_le_of_not_mem ?_
        rw [zero_add, hs0]
        intro h
        have : r < ‖(0 : Euc d)‖ := h.2
        rw [norm_zero] at this
        linarith
      have hτfin : τ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hτs
      have hτlt : ((τ.toNNReal : ℝ≥0) : ℝ≥0∞) < pathExitTime (ball (0 : Euc d) R) (startAt x ω) := by
        rw [ENNReal.coe_toNNReal hτfin]
        exact hτs.trans_lt hsT
      have hmemball : startAt x ω τ.toNNReal ∈ ball (0 : Euc d) R := by
        by_contra hnot
        have hle : pathExitTime (ball (0 : Euc d) R) (startAt x ω) ≤ τ.toNNReal :=
          continuousExitTime_le_of_not_mem (by rw [zero_add]; exact hnot)
        exact absurd hτlt (not_lt.2 hle)
      have hnotU : startAt x ω τ.toNNReal ∉ U := by
        rw [hUo.frontier_eq] at hω
        exact hω.2
      have hcl := hclU (frontier_subset_closure hω)
      have hnr : ‖startAt x ω τ.toNNReal‖ = r := by
        have hnlt : ¬ r < ‖startAt x ω τ.toNNReal‖ := fun hlt => hnotU ⟨hmemball, hlt⟩
        exact le_antisymm (not_lt.mp hnlt) hcl.2
      show ENNReal.ofReal (Real.log R - Real.log r) ≤ ENNReal.ofReal (logBarrier (startAt x ω τ.toNNReal) + Real.log R)
      rw [logBarrier_eq, hnr]
      exact le_of_eq (by ring_nf)
    calc euclideanWienerLaw d E ≤ euclideanWienerLaw d {ω | ENNReal.ofReal (Real.log R - Real.log r) ≤ f ω} := measure_mono_ae hsub
      _ ≤ (∫⁻ ω, f ω ∂euclideanWienerLaw d) / ENNReal.ofReal (Real.log R - Real.log r) :=
        meas_ge_le_lintegral_div hfm.aemeasurable (ENNReal.ofReal_pos.2 hε0).ne' ENNReal.ofReal_ne_top
      _ ≤ _ := ENNReal.div_le_div_right hlint _
  -- letting `r → 0`
  set a := Real.log R - Real.log ‖x‖ with ha
  have ha0 : 0 < a := by have := Real.log_lt_log hxpos hxR; linarith
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_) zero_le
  rw [zero_add]
  set r := min (‖x‖ / 2) (R * Real.exp (-(a / δ))) with hrdef
  have hr : 0 < r := lt_min (by linarith) (mul_pos hR (Real.exp_pos _))
  have hrx : r < ‖x‖ := (min_le_left _ _).trans_lt (by linarith)
  have hlogr : Real.log r ≤ Real.log R - a / δ := by
    have h1 : Real.log r ≤ Real.log (R * Real.exp (-(a / δ))) := Real.log_le_log hr (min_le_right _ _)
    rw [Real.log_mul hR.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    linarith
  refine (hbound r hr hrx).trans (ENNReal.div_le_of_le_mul ?_)
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg δ)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
  have : a / δ ≤ Real.log R - Real.log r := by linarith
  have := (div_le_iff₀ hδ').1 this
  linarith

/-- **From `x ≠ 0`, the Brownian motion never hits `0`.** -/
theorem measure_hit (hd : 2 ≤ d) {x : Euc d} (hx0 : x ≠ 0) : euclideanWienerLaw d {ω | ∃ s : ℝ≥0, startAt x ω s = 0} = 0 := by
  refine measure_mono_null (t := ⋃ n : ℕ, {ω | ∃ s : ℝ≥0, (s : ℝ≥0∞) < pathExitTime (ball (0 : Euc d) (‖x‖ + n + 1)) (startAt x ω) ∧ startAt x ω s = 0}) ?_
    (measure_iUnion_null fun n => measure_hit_before_exit hd hx0 (by have := norm_nonneg x; have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith))
  rintro ω ⟨s, hs⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := s + 1)).exists_bound_of_continuousOn (startAt x ω).continuous.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt M
  refine mem_iUnion.2 ⟨n, s, ?_, hs⟩
  have hle : ((s + 1 : ℝ≥0) : ℝ≥0∞) ≤ pathExitTime (ball (0 : Euc d) (‖x‖ + n + 1)) (startAt x ω) := by
    refine le_iInf fun t => ?_
    have ht : (0 : Euc d) + startAt x ω t.1 ∉ ball 0 (‖x‖ + n + 1) := t.2
    rw [zero_add, mem_ball_zero_iff, not_lt] at ht
    refine ENNReal.coe_le_coe.2 ?_
    by_contra hlt
    have := hM t.1 ⟨zero_le, (not_le.1 hlt).le⟩
    have := norm_nonneg x
    linarith
  exact (ENNReal.coe_lt_coe.2 (lt_add_one s)).trans_le hle

theorem measure_hit' (hd : 2 ≤ d) {x : Euc d} (hx0 : x ≠ 0) : euclideanWienerLaw d {ω | ∃ u : ℝ≥0, x + ω u = 0} = 0 := by
  refine measure_mono_null ?_ (measure_hit hd hx0)
  rintro ω ⟨u, hu⟩
  refine ⟨u / 2, ?_⟩
  have h2 : (2 : ℝ≥0) * (u / 2) = u := by field_simp
  show x + ω (2 * (u / 2)) = 0
  rw [h2]
  exact hu

theorem measurableSet_hitSet : MeasurableSet {p : Euc d × BrownianPath d | ∃ v : ℝ≥0, p.1 + p.2 v = 0} := by
  have h : {p : Euc d × BrownianPath d | ∃ v : ℝ≥0, p.1 + p.2 v = 0} =
      ⋃ N : ℕ, Prod.fst '' {q : (Euc d × BrownianPath d) × Icc (0 : ℝ≥0) N | q.1.1 + q.1.2 q.2 = 0} := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, mem_image]
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨N, hN⟩ := exists_nat_ge v
      exact ⟨N, ⟨p, ⟨v, zero_le, hN⟩⟩, hv, rfl⟩
    · rintro ⟨N, q, hq, rfl⟩
      exact ⟨q.2, hq⟩
  rw [h]
  refine MeasurableSet.iUnion fun N => IsClosed.measurableSet ?_
  have : CompactSpace (Icc (0 : ℝ≥0) N) := isCompact_iff_compactSpace.1 isCompact_Icc
  refine isClosedMap_fst_of_compactSpace _ (isClosed_eq ?_ continuous_const)
  exact (continuous_fst.comp continuous_fst).add
    (ContinuousEval.continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))

/-- **The standard Brownian motion does not hit `0` after a time `t > 0`** (Markov property at `t`). -/
theorem measure_hit_after (hd : 2 ≤ d) {t : ℝ≥0} (ht : 0 < t) : euclideanWienerLaw d {ω | ∃ u : ℝ≥0, ω (t + u) = 0} = 0 := by
  set μ := euclideanWienerLaw d with hμdef
  have hμ := isStandardBrownianLaw_euclideanWienerLaw d
  have : IsProbabilityMeasure μ := hμ.1
  have hA := measurableSet_hitSet (d := d)
  have hf : Measurable fun ω : BrownianPath d => ((0 : Euc d) + ω t, shiftedBrownianPath t ω) :=
    (measurable_const.add (continuous_eval_const t).measurable).prodMk (measurable_shiftedBrownianPath t)
  have hsub : {ω : BrownianPath d | ∃ u : ℝ≥0, ω (t + u) = 0} ⊆
      (fun ω : BrownianPath d => ((0 : Euc d) + ω t, shiftedBrownianPath t ω)) ⁻¹' {p : Euc d × BrownianPath d | ∃ v : ℝ≥0, p.1 + p.2 v = 0} := by
    rintro ω ⟨u, hu⟩
    refine ⟨u, ?_⟩
    show 0 + ω t + (ω (t + u) - ω t) = 0
    rw [hu]
    abel
  refine measure_mono_null hsub ?_
  rw [← Measure.map_apply hf hA, standardBrownianLaw_map_eval_shift hμ 0 t, Measure.prod_apply hA]
  have hd1 : 0 < d := by omega
  have hν0 : (μ.map fun ω : BrownianPath d => (0 : Euc d) + ω t) {0} = 0 := by
    have hm0 : Measurable fun ω : BrownianPath d => (0 : Euc d) + ω t := measurable_const.add (continuous_eval_const t).measurable
    rw [Measure.map_apply hm0 (measurableSet_singleton 0)]
    have hlaw := ((hμ.2.1 ⟨0, hd1⟩).toIsPreBrownianReal.hasLaw_eval t).map_eq
    have := nullSingletonClass_gaussianReal (μ := 0) ht.ne'
    have h0 : (gaussianReal 0 t) {0} = 0 := measure_singleton 0
    have hmi : Measurable fun ω : BrownianPath d => (ω t).ofLp ⟨0, hd1⟩ :=
      ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) ⟨0, hd1⟩).comp (continuous_eval_const t)).measurable
    rw [← hlaw, Measure.map_apply hmi (measurableSet_singleton 0)] at h0
    refine measure_mono_null (fun ω hω => ?_) h0
    have hω' : ω t = 0 := by simpa using hω
    show ω t ⟨0, hd1⟩ ∈ ({0} : Set ℝ)
    rw [hω']
    rfl
  have hae : ∀ᵐ y ∂(μ.map fun ω : BrownianPath d => (0 : Euc d) + ω t), y ≠ 0 := by
    rw [ae_iff]
    simpa using hν0
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [hae] with y hy
  exact measure_hit' hd hy

/-- **The standard Brownian motion in `d ≥ 2` does not return to `0`.** -/
theorem ae_ne_zero (hd : 2 ≤ d) : ∀ᵐ ω ∂euclideanWienerLaw d, ∀ u : ℝ≥0, 0 < u → ω u ≠ 0 := by
  rw [ae_iff]
  refine measure_mono_null ?_ (measure_iUnion_null fun n : ℕ => measure_hit_after hd (t := 1 / ((n : ℝ≥0) + 1)) (by positivity))
  intro ω hω
  simp only [mem_ofPred_eq, not_forall, not_not, exists_prop] at hω
  obtain ⟨u, hu, hω⟩ := hω
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hu
  refine mem_iUnion.2 ⟨n, u - 1 / ((n : ℝ≥0) + 1), ?_⟩
  rw [add_tsub_cancel_of_le hn.le]
  exact hω

theorem exists_nat_mem_Icc {s : ℝ} (hs : 0 < s) : ∃ n : ℕ, 1 / ((n : ℝ) + 1) ≤ s ∧ s ≤ n + 1 := by
  obtain ⟨n, hn⟩ := exists_nat_ge (max s s⁻¹)
  refine ⟨n, ?_, by linarith [le_max_left s s⁻¹]⟩
  have h1 : s⁻¹ ≤ n + 1 := by linarith [le_max_right s s⁻¹]
  rw [div_le_iff₀ (by positivity)]
  have := (inv_le_iff_one_le_mul₀ hs).1 h1
  linarith

theorem measurableSet_polar : MeasurableSet {w : PathR d | ∀ s : ℝ, s ≠ 0 → w s ≠ 0} := by
  have h : {w : PathR d | ∀ s : ℝ, s ≠ 0 → w s ≠ 0} = ⋂ n : ℕ, ({w : PathR d | MapsTo w (Icc (1 / ((n : ℝ) + 1)) (n + 1)) {0}ᶜ} ∩
      {w : PathR d | MapsTo w (Icc (-((n : ℝ) + 1)) (-(1 / ((n : ℝ) + 1)))) {0}ᶜ}) := by
    ext w
    simp only [mem_ofPred_eq, mem_iInter, mem_inter_iff]
    constructor
    · intro hw n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      refine ⟨fun s hs => hw s (hpos.trans_le hs.1).ne', fun s hs => hw s ?_⟩
      have := hs.2
      linarith
    · intro hw s hs
      rcases hs.lt_or_gt with h | h
      · obtain ⟨n, hn1, hn2⟩ := exists_nat_mem_Icc (neg_pos.2 h)
        exact (hw n).2 ⟨by linarith, by linarith⟩
      · obtain ⟨n, hn1, hn2⟩ := exists_nat_mem_Icc h
        exact (hw n).1 ⟨hn1, hn2⟩
  rw [h]
  exact MeasurableSet.iInter fun n => ((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc isOpen_compl_singleton).measurableSet).inter
    ((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc isOpen_compl_singleton).measurableSet)

/-- **`BMPolarInput`**: points are polar for the two-sided Brownian motion. -/
theorem bmPolarInput : BMPolarInput := by
  intro d hd
  have hd2 : 2 ≤ d := by omega
  rw [← map_glueR_bm2, ae_map_iff measurable_glueR.aemeasurable measurableSet_polar]
  have h1 := (ae_ne_zero (d := d) hd2).and (ae_zero_wiener (d := d))
  have hp1 : ∀ᵐ p ∂bm2 d, (∀ u : ℝ≥0, 0 < u → p.1 u ≠ 0) ∧ p.1 0 = 0 :=
    (Measure.quasiMeasurePreserving_fst (μ := euclideanWienerLaw d) (ν := euclideanWienerLaw d)).ae h1
  have hp2 : ∀ᵐ p ∂bm2 d, (∀ u : ℝ≥0, 0 < u → p.2 u ≠ 0) ∧ p.2 0 = 0 :=
    (Measure.quasiMeasurePreserving_snd (μ := euclideanWienerLaw d) (ν := euclideanWienerLaw d)).ae h1
  filter_upwards [hp1, hp2] with p hq1 hq2 s hs
  show p.1 s.toNNReal - p.1 0 + (p.2 (-s).toNNReal - p.2 0) ≠ 0
  rcases hs.lt_or_gt with h | h
  · rw [Real.toNNReal_of_nonpos h.le, hq1.2, hq2.2, sub_zero, sub_zero, zero_add]
    exact hq2.1 _ (Real.toNNReal_pos.2 (neg_pos.2 h))
  · rw [Real.toNNReal_of_nonpos (by linarith : -s ≤ 0), hq1.2, hq2.2, sub_zero, sub_self, add_zero]
    exact hq1.1 _ (Real.toNNReal_pos.2 h)

/-- **Theorem 5.8 in the form `(6.D)`: `RerootingInput`**, from the project's `gmcInput`, `massBoundsInput` (GST-W4) and `clockInput` (GST-W9). -/
theorem rerootingInput : RerootingInput :=
  rerootingInput_of_field_inputs gmcInput massBoundsInput clockInput bmPolarInput

end Rerooting
end GMCTilings
