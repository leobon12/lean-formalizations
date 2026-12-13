import CriticalCase.CD.Radial.EnvField
import CriticalCase.CD.Radial.RootCompletion

/-!
# MEAS: the critical environment metric is measurable in the environment, everywhere (packet P-CD-E-MEAS)

Source: CD = `source/conformal-dimension-2026-11-23.txt`, §5.1 (l. 814–835; measurability is implicit, node
`cd.s5.1.measurability`); plan `planning/PLAN-CD-ENDGAME.md`, step MEAS and part (d); normative statement
`planning/drafts/PLAN-CD-ENDGAME/Probe.lean` (`-- STEP MEAS`).

**Headline** `measurable_envMetricCrit`: for every `ξ > 0`, every measurable `D`, every `γ` and every continuous `f`,
`ω ↦ envMetricCrit D γ ξ ω f` is measurable (no exceptional set, no Cauchy property).

Route (plan (d)):
1. `uClock ξ 0 ω ≥ 0` on `[0, ∞)` for every `ω` (`uClock_nonneg_of_nonneg`), so `v = 2 min(u, 0)` vanishes there.
2. `kdot x t = 0` for `t < log ‖x‖ − log 2`; replacing `v` by its truncation `v(max t T)` (bounded, continuous) does not
   change `P(v)` on `‖x‖ > r` (`projP_eq_projP_vTrunc`); hence `radCorr ξ ω` is continuous at every `x ≠ 0`, for every
   `ω` (`continuousAt_radCorr`), and so is the pre-weight `cutF` (`continuousAt_cutF_of_ne`).
3. Continuity of `cutF γ ξ n ω` is then continuity at `0`, a countable condition over a dense sequence
   (`continuous_cutF_iff`); the continuity event is measurable (`measurableSet_continuous_cutF`), so the weight
   `critCutW` is measurable (`measurable_critCutW_add`), and CDL's `measurable_limMetric` concludes.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
open HigherDimLFPP (Rd)

namespace CriticalCase.CD.Radial.EnvMeasurable

open ConformalDimension ConformalDimension.Radial HigherDimLQGMetric

variable {d : ℕ} {ξ : ℝ}

/-! ### Step 1: the clock is nonnegative on `[0, ∞)`, every environment -/

/-- `u(t) ≥ 0` for `t ≥ 0`, for every environment (`ξ > 0`, `a = 0`). -/
theorem uClock_nonneg_of_nonneg (hξ : 0 < ξ) (ω : envSpace d) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ uClock ξ 0 ω t := by
  by_cases hg : ω ∈ goodSet d 0
  · rw [uClock_of_mem hg]
    rcases eq_or_ne (jInt ξ ω 0) 0 with h0 | h0
    · simp [h0]
    · have hI : IntegrableOn (fun v => Real.exp (ξ * ω.1 v)) (Iic 0) := by
        by_contra hI
        exact h0 (by rw [jInt]; exact integral_undef hI)
      have hpos : 0 < jInt ξ ω 0 :=
        lt_of_le_of_ne (setIntegral_nonneg measurableSet_Iic fun v _ => (Real.exp_pos _).le) (Ne.symm h0)
      have hle : jInt ξ ω 0 ≤ jInt ξ ω t :=
        setIntegral_mono_set (integrableOn_Iic_of_Iic_zero (continuous_expPath' ξ ω) hI t)
          (ae_of_all _ fun v => (Real.exp_pos _).le) (Iic_subset_Iic.2 ht).eventuallyLE
      exact mul_nonneg (inv_nonneg.2 hξ.le) (Real.log_nonneg ((one_le_div hpos).2 hle))
  · rw [uClock_of_not_mem hg]
    exact ht

/-! ### Step 2: `radCorr ξ ω` is continuous off the origin, every environment -/

/-- The truncation `t ↦ 2 min(u(max t T), 0)` of the radial profile. -/
def vTrunc (ξ : ℝ) (ω : envSpace d) (T : ℝ) (t : ℝ) : ℝ := 2 * min (uClock ξ 0 ω (max t T)) 0

theorem continuous_vTrunc (ξ : ℝ) (ω : envSpace d) (T : ℝ) : Continuous (vTrunc ξ ω T) :=
  continuous_const.mul (((continuous_uClock_zero ξ ω).comp (continuous_id.max continuous_const)).min
    continuous_const)

theorem linGrowth_vTrunc (hξ : 0 < ξ) (ω : envSpace d) (T : ℝ) : Field.LinGrowth (vTrunc ξ ω T) := by
  have hg : Continuous fun s => 2 * min (uClock ξ 0 ω s) 0 :=
    continuous_const.mul ((continuous_uClock_zero ξ ω).min continuous_const)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := T) (b := 0)).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max M 0, fun t => ?_⟩
  have hb : |vTrunc ξ ω T t| ≤ max M 0 := by
    unfold vTrunc
    rcases le_or_gt 0 (max t T) with h | h
    · rw [min_eq_right (uClock_nonneg_of_nonneg hξ ω h), mul_zero, abs_zero]
      exact le_max_right _ _
    · have hm : max t T ∈ Icc T 0 := ⟨le_max_right _ _, h.le⟩
      have := hM _ hm
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)
  have h1 : 0 ≤ max M 0 := le_max_right _ _
  nlinarith [abs_nonneg t]

/-- On `‖x‖ > r` the truncation at `T = log r − log 2` does not change `P(2u⁻)(x)`. -/
theorem projP_eq_projP_vTrunc (ω : envSpace d) {r : ℝ} (hr : 0 < r) {x : Rd d} (hx : r < ‖x‖) :
    Field.projP (fun t => 2 * min (uClock ξ 0 ω t) 0) x =
      Field.projP (vTrunc ξ ω (Real.log r - Real.log 2)) x := by
  obtain ⟨C, -, hC⟩ := Field.exists_abs_kdot_le (d := d)
  unfold Field.projP
  congr 1
  funext t
  set T := Real.log r - Real.log 2 with hT
  by_cases ht : T ≤ t
  · simp only [vTrunc, max_eq_left ht]
  · have h1 : Real.exp (-T) * r = 2 := by
      rw [show -T = Real.log 2 - Real.log r by rw [hT]; ring, Real.exp_sub, Real.exp_log two_pos,
        Real.exp_log hr]
      field_simp
    have h2 : Real.exp (-T) < Real.exp (-t) := Real.exp_lt_exp.2 (by linarith)
    have h3 : Real.exp (-T) * r < Real.exp (-t) * ‖x‖ :=
      mul_lt_mul'' h2 hx (Real.exp_pos _).le hr.le
    rw [(hC x t).2 (by linarith), mul_zero, mul_zero]

/-- **`radCorr ξ ω` is continuous at every `x ≠ 0`, for every environment** (`ξ > 0`). -/
theorem continuousAt_radCorr [NeZero d] (hξ : 0 < ξ) (ω : envSpace d) {x₀ : Rd d} (hx₀ : x₀ ≠ 0) :
    ContinuousAt (radCorr ξ ω) x₀ := by
  have hn : 0 < ‖x₀‖ := norm_pos_iff.2 hx₀
  set r := ‖x₀‖ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hcont : ContinuousOn (Field.projP (d := d) (vTrunc ξ ω (Real.log r - Real.log 2))) {x | x ≠ 0} :=
    Field.continuousOn_projP (linGrowth_vTrunc hξ ω _) (continuous_vTrunc ξ ω _).measurable
  have hat := hcont.continuousAt (isOpen_compl_singleton.mem_nhds hx₀)
  refine hat.congr ?_
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (show r < ‖x₀‖ by linarith)] with x hx
  exact (projP_eq_projP_vTrunc ω hr0 hx).symm

/-- The pre-weight `cutF` is continuous at every `z ≠ 0`, for every environment. -/
theorem continuousAt_cutF_of_ne [NeZero d] (hξ : 0 < ξ) (γ : ℝ) (n : ℕ) (ω : envSpace d) {z₀ : Rd d}
    (hz₀ : z₀ ≠ 0) : ContinuousAt (RootCompletion.cutF γ ξ n ω) z₀ := by
  have hU : {x : Rd d | x ≠ 0} ∈ 𝓝 z₀ := isOpen_compl_singleton.mem_nhds hz₀
  have h1 : ContinuousAt (fun z : Rd d => Real.log ‖z‖) z₀ :=
    continuous_norm.continuousAt.log (norm_ne_zero_iff.2 hz₀)
  have h2 : ContinuousAt (radCorr ξ ω) z₀ := continuousAt_radCorr hξ ω hz₀
  have hG : ContinuousAt (fun z => min (-γ * Real.log ‖z‖ + radCorr ξ ω z) (γ * Real.log ((n : ℝ) + 1)) -
      ξ⁻¹ * Real.log (jInt ξ ω 0)) z₀ :=
    (((continuousAt_const.mul h1).add h2).min continuousAt_const).sub continuousAt_const
  refine hG.congr ?_
  filter_upwards [hU] with z hz
  have hz' : z ≠ 0 := hz
  simp only [RootCompletion.cutF, hz', ↓reduceIte]
  rfl

/-! ### Step 3: the continuity event is measurable; the weights are measurable -/

/-- Continuity of `cutF γ ξ n ω` is a countable condition along the dense sequence of `ℝ^d`. -/
theorem continuous_cutF_iff [NeZero d] (hξ : 0 < ξ) (γ : ℝ) (n : ℕ) (ω : envSpace d) :
    Continuous (RootCompletion.cutF γ ξ n ω) ↔
      ∀ k : ℕ, ∃ m : ℕ, ∀ j : ℕ, TopologicalSpace.denseSeq (Rd d) j ≠ 0 →
        ‖TopologicalSpace.denseSeq (Rd d) j‖ < 1 / ((m : ℝ) + 1) →
          |RootCompletion.cutF γ ξ n ω (TopologicalSpace.denseSeq (Rd d) j) - RootCompletion.cutF γ ξ n ω 0| ≤
            1 / ((k : ℝ) + 1) := by
  set s := TopologicalSpace.denseSeq (Rd d) with hs
  set F := RootCompletion.cutF γ ξ n ω with hF
  constructor
  · intro hc k
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 hc.continuousAt (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    refine ⟨m, fun j _ hj => ?_⟩
    have := hδ' (x := s j) (by rw [dist_zero_right]; linarith)
    rw [Real.dist_eq] at this
    exact this.le
  · intro h
    refine continuous_iff_continuousAt.2 fun z₀ => ?_
    by_cases hz₀ : z₀ ≠ 0
    · exact continuousAt_cutF_of_ne hξ γ n ω hz₀
    rw [not_ne_iff] at hz₀
    subst hz₀
    refine Metric.continuousAt_iff.2 fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨m, hm⟩ := h k
    refine ⟨1 / ((m : ℝ) + 1), by positivity, fun {z} hz => ?_⟩
    rw [dist_zero_right] at hz
    rw [Real.dist_eq]
    by_cases hz0 : z = 0
    · rw [hz0, sub_self, abs_zero]
      exact hε
    refine lt_of_le_of_lt ?_ hk
    refine le_of_forall_pos_lt_add fun η hη => ?_
    obtain ⟨δ', hδ', hδ''⟩ := Metric.continuousAt_iff.1 (continuousAt_cutF_of_ne hξ γ n ω hz0) η hη
    have hU : IsOpen (ball z δ' ∩ (ball (0 : Rd d) (1 / ((m : ℝ) + 1)) ∩ {0}ᶜ)) :=
      isOpen_ball.inter (isOpen_ball.inter isOpen_compl_singleton)
    obtain ⟨j, hj1, hj2, hj3⟩ := (TopologicalSpace.denseRange_denseSeq (Rd d)).exists_mem_open hU
      ⟨z, mem_ball_self hδ', mem_ball_zero_iff.2 hz, hz0⟩
    have h1 := hδ'' (x := s j) hj1
    rw [Real.dist_eq] at h1
    have h2 := hm j hj3 (mem_ball_zero_iff.1 hj2)
    calc |F z - F 0| ≤ |F z - F (s j)| + |F (s j) - F 0| := abs_sub_le _ _ _
      _ < 1 / ((k : ℝ) + 1) + η := by rw [abs_sub_comm] at h1; linarith

/-- **The continuity event of the pre-weight is measurable** (every `γ`, `ξ > 0`). -/
theorem measurableSet_continuous_cutF [NeZero d] (hξ : 0 < ξ) (γ : ℝ) (n : ℕ) :
    MeasurableSet {ω : envSpace d | Continuous (RootCompletion.cutF γ ξ n ω)} := by
  have e : {ω : envSpace d | Continuous (RootCompletion.cutF γ ξ n ω)} = {ω | ∀ k : ℕ, ∃ m : ℕ, ∀ j : ℕ,
      TopologicalSpace.denseSeq (Rd d) j ≠ 0 → ‖TopologicalSpace.denseSeq (Rd d) j‖ < 1 / ((m : ℝ) + 1) →
        |RootCompletion.cutF γ ξ n ω (TopologicalSpace.denseSeq (Rd d) j) - RootCompletion.cutF γ ξ n ω 0| ≤
          1 / ((k : ℝ) + 1)} :=
    Set.ext fun ω => continuous_cutF_iff hξ γ n ω
  rw [e]
  refine measurableSet_setOfPred.2 (Measurable.forall fun k => Measurable.exists fun m => Measurable.forall fun j => ?_)
  refine measurable_const.imp (measurable_const.imp (measurableSet_setOfPred.1 ?_))
  exact measurableSet_le (((RootCompletion.measurable_cutF_env γ ξ n _).sub
    (RootCompletion.measurable_cutF_env γ ξ n 0)).abs) measurable_const

/-- **The critical cut-off weight (plus a fixed continuous `f`) is measurable in the environment, everywhere.** -/
theorem measurable_critCutW_add [NeZero d] (hξ : 0 < ξ) (γ : ℝ) (n : ℕ) (f : C(Rd d, ℝ)) :
    Measurable fun ω : envSpace d => critCutW γ ξ n ω + f := by
  refine ContinuousMap.measurable_iff_eval.2 fun z => ?_
  have e : (fun ω : envSpace d => (critCutW γ ξ n ω + f) z) =
      fun ω => {ω : envSpace d | Continuous (RootCompletion.cutF γ ξ n ω)}.indicator
        (fun ω => RootCompletion.cutF γ ξ n ω z) ω + f z := by
    funext ω
    have hw : critCutW γ ξ n ω = RootCompletion.Local.critCutW γ ξ n ω := rfl
    rw [ContinuousMap.add_apply, hw]
    by_cases hc : Continuous (RootCompletion.cutF γ ξ n ω)
    · rw [Set.indicator_of_mem (show ω ∈ {ω : envSpace d | Continuous (RootCompletion.cutF γ ξ n ω)} from hc),
        RootCompletion.critCutW_apply hc z]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω : envSpace d | Continuous (RootCompletion.cutF γ ξ n ω)} from hc),
        RootCompletion.critCutW_eq_dite]
      simp only [hc, ↓reduceDIte, ContinuousMap.zero_apply]
  rw [e]
  exact ((RootCompletion.measurable_cutF_env γ ξ n z).indicator (measurableSet_continuous_cutF hξ γ n)).add_const _

end CriticalCase.CD.Radial.EnvMeasurable

namespace CriticalCase.CD.Radial

open ConformalDimension ConformalDimension.Radial HigherDimLQGMetric

section Radial

variable {d : ℕ} [NeZero d] {ξ : ℝ} {D : DistRd d → ContMetric d}

/-- **MEAS** (plan PLAN-CD-ENDGAME, step MEAS; CD §5.1, `cd.s5.1.measurability`): the critical environment metric is a
measurable function of the environment, for every `ξ > 0`, every measurable `D`, every `γ` and every continuous `f`,
with no exceptional set. -/
theorem measurable_envMetricCrit (hξ : 0 < ξ) (hDm : Measurable D) (γ : ℝ) (f : C(Rd d, ℝ)) :
    Measurable fun e : envSpace d => envMetricCrit D γ ξ e f :=
  measurable_limMetric fun n => hDm.comp (measurable_addFun.comp
    (((Field.measurable_envField 0).comp (measurable_brownianPart ξ)).prodMk
      (EnvMeasurable.measurable_critCutW_add hξ γ n f)))

end Radial

end CriticalCase.CD.Radial
