import GMCTilings.Clock.Divergence
import ParameterizedWalk.Coupling.TimeChange

/-!
# The time change of the clock (bridge 3 of ruling G9, second half)

`IsFullClock F`: `F` is a continuous strictly increasing bijection of `[0, ∞)`.

* `timeChangedPath_univ_apply`: along a full clock, `X_t = W(F⁻¹ t)`;
* `aemeasurable_lbmPath_of_ae`: the LBM path is an a.e. measurable function of the Wiener path;
* `timeChangedPath_eq_of_pwClock`, `targetPath_eq_stoppedPath`: PW's time change of the killed clock is the LBM stopped at the time of the killed clock, and so PW's target path is the LBM
  stopped at the exit from `U`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

attribute [local irreducible] mollTest

/-- `F` is a continuous strictly increasing bijection of `[0, ∞)`. -/
structure IsFullClock (F : ℝ≥0 → ℝ≥0) : Prop where
  zero : F 0 = 0
  cont : Continuous F
  strict : StrictMono F
  tendsto : Tendsto F atTop atTop

namespace IsFullClock

variable {F : ℝ≥0 → ℝ≥0}

theorem surjective (h : IsFullClock F) : Function.Surjective F := by
  intro y
  obtain ⟨T, hT⟩ := (tendsto_atTop.1 h.tendsto y).exists
  have h0 : F 0 ≤ y := by rw [h.zero]; exact zero_le
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (zero_le) h.cont.continuousOn ⟨h0, hT⟩
  exact ⟨s, hs⟩

/-- The inverse. -/
noncomputable def inv (h : IsFullClock F) : ℝ≥0 ≃o ℝ≥0 := h.strict.orderIsoOfSurjective F h.surjective

theorem inv_apply (h : IsFullClock F) (s : ℝ≥0) : h.inv s = F s := rfl

theorem continuous_inv_symm (h : IsFullClock F) : Continuous h.inv.symm := h.inv.symm.continuous

theorem apply_symm (h : IsFullClock F) (t : ℝ≥0) : F (h.inv.symm t) = t := h.inv.apply_symm_apply t

theorem symm_apply (h : IsFullClock F) (s : ℝ≥0) : h.inv.symm (F s) = s := h.inv.symm_apply_apply s

/-- `inf {s : F s > t} = F⁻¹ t`. -/
theorem iInf_lt_eq (h : IsFullClock F) (t : ℝ≥0) :
    ⨅ s ∈ {s : ℝ≥0 | t < F s}, (s : ℝ≥0∞) = (h.inv.symm t : ℝ≥0) := by
  refine le_antisymm ?_ (le_iInf₂ fun s hs => ?_)
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hmem : (h.inv.symm t + ε) ∈ {s : ℝ≥0 | t < F s} := by
      have h1 : h.inv.symm t < h.inv.symm t + ε := lt_add_of_pos_right _ hε
      have h2 := h.strict h1
      rwa [h.apply_symm] at h2
    refine (iInf₂_le (f := fun (s : ℝ≥0) (_ : s ∈ {s : ℝ≥0 | t < F s}) => (s : ℝ≥0∞)) _ hmem).trans ?_
    push_cast
    exact le_rfl
  · have hs' : t < F s := hs
    have h1 : h.inv.symm t < s := by
      rw [← h.strict.lt_iff_lt, h.apply_symm]
      exact hs'
    exact ENNReal.coe_le_coe.2 h1.le

end IsFullClock

theorem pathExitTime_univ (f : BrownianPath d) : pathExitTime univ f = ⊤ := by
  have : IsEmpty {t : ℝ≥0 // (0 : Euc d) + f t ∉ univ} := ⟨fun t => t.2 (mem_univ _)⟩
  unfold pathExitTime continuousExitTime
  exact iInf_of_empty _

/-- The value of a time change as soon as the inverse is continuous. -/
theorem timeChangedPath_apply_of_eq {D : Set (Euc d)} {A : BrownianPath d → ℝ≥0 → ℝ≥0} {f : BrownianPath d} {g : ℝ≥0 → ℝ≥0} (hg : Continuous g)
    (h : ∀ t, f (inverseTime D A f t).toNNReal = f (g t)) (t : ℝ≥0) : timeChangedPath D A f t = f (g t) := by
  have hfun : (fun t : ℝ≥0 => f (inverseTime D A f t).toNNReal) = fun t => f (g t) := funext h
  have hcont : Continuous fun t : ℝ≥0 => f (inverseTime D A f t).toNNReal := by
    rw [hfun]
    exact f.continuous.comp hg
  rw [timeChangedPath, dite_eq_left_of_eq_true (eq_true hcont)]
  exact h t

/-- **Along a full clock, `X_t = f(F⁻¹ t)`.** -/
theorem timeChangedPath_univ_apply {A : BrownianPath d → ℝ≥0 → ℝ≥0} {f : BrownianPath d} (hF : IsFullClock (A f)) (t : ℝ≥0) :
    timeChangedPath univ A f t = f (hF.inv.symm t) := by
  refine timeChangedPath_apply_of_eq hF.continuous_inv_symm (fun t => ?_) t
  rw [inverseTime, pathExitTime_univ, min_top_right, hF.iInf_lt_eq, ENNReal.toNNReal_coe]

theorem lbmPath_path_apply {ν : Measure (Euc d)} {ω : BrownianPath d} (hF : IsFullClock (clock ν ω)) (t : ℝ≥0) :
    (lbmPath ν ω).path t = ω (hF.inv.symm t) := timeChangedPath_univ_apply (A := clock ν) hF t

section Measurable

variable {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν]

/-- **The LBM path is an a.e. measurable function of the Wiener path.** -/
theorem aemeasurable_lbmPath_of_ae (h : ∀ᵐ ω ∂euclideanWienerLaw d, ClockExists ν ω ∧ IsFullClock (clock ν ω)) :
    AEMeasurable (lbmPath ν) (euclideanWienerLaw d) := by
  have hZ : AEMeasurable (fun ω => (lbmPath ν ω).path) (euclideanWienerLaw d) := by
    refine aemeasurable_continuousMap_of_eval fun i => ?_
    set t := TopologicalSpace.denseSeq ℝ≥0 i
    have hmeas : Measurable fun ω : BrownianPath d => ω (denseInverse (clockLS ν) univ ω t).toNNReal := by
      have hc : Continuous fun q : BrownianPath d × ℝ≥0 => q.1 q.2 := continuous_eval
      refine hc.measurable.comp (measurable_id.prodMk ?_)
      exact ENNReal.measurable_toNNReal.comp (measurable_denseInverse (measurable_clockLS ν) isOpen_univ t)
    refine ⟨_, hmeas, ?_⟩
    filter_upwards [h] with ω ⟨hex, hF⟩
    have he : clockLS ν ω = clock ν ω := funext fun t => (hex.clock_eq_clockLS t).symm
    have hF' : IsFullClock (clockLS ν ω) := by rwa [he]
    have h1 : denseInverse (clockLS ν) univ ω t = inverseTime univ (clockLS ν) ω t :=
      denseInverse_eq_inverseTime hF'.cont t
    rw [lbmPath_path_apply hF, h1, inverseTime, pathExitTime_univ, min_top_right, hF'.iInf_lt_eq, ENNReal.toNNReal_coe]
    have : hF.inv.symm t = hF'.inv.symm t := by
      apply hF'.strict.injective
      rw [hF'.apply_symm, he, hF.apply_symm]
    rw [this]
  exact PathSpace.measurable_mk.comp_aemeasurable hZ

end Measurable

/-! ### PW's time change of the killed clock -/

section Target

variable {ν : Measure (Euc d)} {D U : Set (Euc d)} {A : BrownianPath d → ℝ≥0 → ℝ≥0} {ω : BrownianPath d}

/-- **PW's time change of the killed clock is the LBM, stopped at the clock time of the exit.** -/
theorem timeChangedPath_eq_of_pwClock {x : Euc d} (hF : IsFullClock (clock ν (pathFrom x ω)))
    (hτ : pathExitTime D (startAt x ω) ≠ ⊤) (hpw : ∀ s, A (startAt x ω) s = pwClock ν D (startAt x ω) s) (t : ℝ≥0) :
    timeChangedPath D A (startAt x ω) t =
      pathFrom x ω (min (hF.inv.symm t) (2 * (pathExitTime D (startAt x ω)).toNNReal)) := by
  set f := startAt x ω with hf
  set T := (pathExitTime D f).toNNReal with hT
  have hTc : (T : ℝ≥0∞) = pathExitTime D f := ENNReal.coe_toNNReal hτ
  have hA : ∀ s : ℝ≥0, A f s = clock ν (pathFrom x ω) (2 * min s T) := by
    intro s
    rw [hpw s]
    unfold pwClock
    rw [hf, halfSpeed_startAt, ← hf, ← hTc, ← ENNReal.coe_min, ENNReal.toNNReal_coe]
  set σ := hF.inv.symm with hσ
  have hval : ∀ t, inverseTime D A f t = ((min (σ t / 2) T : ℝ≥0) : ℝ≥0∞) := by
    intro t
    rw [inverseTime, ENNReal.coe_min, ← hTc]
    have hmem : ∀ s : ℝ≥0, t < A f s ↔ σ t < 2 * min s T := by
      intro s
      have h1 := hF.strict.lt_iff_lt (a := σ t) (b := 2 * min s T)
      rw [hσ, hF.apply_symm] at h1
      rw [hA s]
      exact h1
    by_cases htT : σ t < 2 * T
    · -- the infimum is `σ t / 2`
      have hinf : ⨅ s ∈ {s : ℝ≥0 | t < A f s}, (s : ℝ≥0∞) = ((σ t / 2 : ℝ≥0) : ℝ≥0∞) := by
        refine le_antisymm ?_ (le_iInf₂ fun s hs => ?_)
        · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
          have hhalf : σ t / 2 < T := by
            rw [div_lt_iff₀ (by norm_num)]
            rwa [mul_comm]
          obtain ⟨s, hs1, hs2⟩ : ∃ s : ℝ≥0, σ t / 2 < s ∧ s < min (σ t / 2 + ε) T := by
            exact exists_between (lt_min (lt_add_of_pos_right _ hε) hhalf)
          have hsm : s ∈ {s : ℝ≥0 | t < A f s} := by
            refine (hmem s).2 ?_
            rw [min_eq_left (hs2.le.trans (min_le_right _ _))]
            rw [div_lt_iff₀ (by norm_num)] at hs1
            rwa [mul_comm]
          refine (iInf₂_le (f := fun (s : ℝ≥0) (_ : s ∈ {s : ℝ≥0 | t < A f s}) => (s : ℝ≥0∞)) _ hsm).trans ?_
          have := hs2.le.trans (min_le_left _ _)
          exact_mod_cast this
        · have h1 := (hmem s).1 hs
          have h2 : σ t < 2 * s := h1.trans_le (mul_le_mul_right (min_le_left _ _) _)
          refine ENNReal.coe_le_coe.2 ?_
          rw [div_le_iff₀ (by norm_num), mul_comm]
          exact h2.le
      rw [hinf]
    · -- the set is empty
      rw [not_lt] at htT
      have hempty : ∀ s : ℝ≥0, ¬ t < A f s := fun s hs => by
        have h1 := (hmem s).1 hs
        exact absurd (h1.trans_le (mul_le_mul_right (min_le_right _ _) _)) (not_lt.2 htT)
      have hinf : ⨅ s ∈ {s : ℝ≥0 | t < A f s}, (s : ℝ≥0∞) = ⊤ := by
        refine iInf₂_eq_top.2 fun s hs => absurd hs (hempty s)
      rw [hinf, top_inf_eq, hTc, min_eq_right]
      rw [← hTc]
      refine ENNReal.coe_le_coe.2 ?_
      rw [le_div_iff₀ (by norm_num), mul_comm]
      exact htT
  have hfeval : ∀ s : ℝ≥0, f (s / 2) = pathFrom x ω s := by
    intro s
    rw [hf, startAt_apply, pathFrom_apply, mul_div_cancel₀ _ (two_ne_zero)]
  have hge : Continuous fun t => min (σ t / 2) T := by
    exact (hF.continuous_inv_symm.div_const 2).min continuous_const
  have hmain := timeChangedPath_apply_of_eq (D := D) (A := A) (f := f) hge (fun t => by rw [hval, ENNReal.toNNReal_coe]) t
  rw [hmain, ← hfeval]
  congr 2
  rcases le_total (σ t) (2 * T) with h | h
  · rw [min_eq_left h, min_eq_left]
    rw [div_le_iff₀ (by norm_num), mul_comm]
    exact h
  · rw [min_eq_right h, min_eq_right, mul_div_cancel_left₀ _ two_ne_zero]
    rw [le_div_iff₀ (by norm_num), mul_comm]
    exact h

/-- **Bridge 3, second half**: PW's target path is the LBM, stopped at the exit from `U`. -/
theorem targetPath_eq_stoppedPath (hUo : IsOpen U) (hDo : IsOpen D) (hUD : U ⊆ D) {x : Euc d} (hF : IsFullClock (clock ν (pathFrom x ω)))
    (hτ : pathExitTime D (startAt x ω) ≠ ⊤) (hpw : ∀ s, A (startAt x ω) s = pwClock ν D (startAt x ω) s) :
    targetPath U D A x ω = stoppedPath U (timeChangedPath univ (clock ν) (pathFrom x ω)) := by
  set X := timeChangedPath univ (clock ν) (pathFrom x ω) with hX
  have hXv : ∀ t, X t = pathFrom x ω (hF.inv.symm t) := fun t => timeChangedPath_univ_apply (A := clock ν) hF t
  set T := (pathExitTime D (startAt x ω)).toNNReal with hT
  set T' := clock ν (pathFrom x ω) (2 * T) with hT'
  set Y := timeChangedPath D A (startAt x ω) with hY
  have hYv : ∀ t, Y t = X (min t T') := by
    intro t
    rw [hY, timeChangedPath_eq_of_pwClock hF hτ hpw t, hXv]
    congr 1
    rcases le_total t T' with h | h
    · rw [min_eq_left h, min_eq_left]
      have := hF.inv.symm.monotone h
      rwa [hT', hF.symm_apply] at this
    · rw [min_eq_right h, min_eq_right, hT', hF.symm_apply]
      have := hF.inv.symm.monotone h
      rwa [hT', hF.symm_apply] at this
  -- the exit from `D` happens at the clock time `T'`
  have hend : X T' ∉ U := by
    rw [hXv, hT', hF.symm_apply]
    have hout : (0 : Euc d) + startAt x ω (continuousExitTime D 0 (startAt x ω)).toNNReal ∉ D :=
      continuousExitTime_not_mem hDo hτ
    rw [zero_add] at hout
    have e : startAt x ω (pathExitTime D (startAt x ω)).toNNReal = pathFrom x ω (2 * T) := by
      rw [startAt_apply, pathFrom_apply]
    have : startAt x ω (continuousExitTime D 0 (startAt x ω)).toNNReal = pathFrom x ω (2 * T) := e
    rw [this] at hout
    exact fun h => hout (hUD h)
  have hσle : pathExitTime U X ≤ T' := pathExitTime_le_of_notMem hend
  have hσfin : pathExitTime U X ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hσle
  set σ := (pathExitTime U X).toNNReal with hσ
  have hσc : (σ : ℝ≥0∞) = pathExitTime U X := ENNReal.coe_toNNReal hσfin
  have hσT : σ ≤ T' := by
    rw [← ENNReal.coe_le_coe, hσc]
    exact hσle
  have hexit : pathExitTime U Y = pathExitTime U X := by
    refine le_antisymm ?_ ?_
    · rw [← hσc]
      refine pathExitTime_le_of_notMem ?_
      rw [hYv, min_eq_left hσT]
      have hout : (0 : Euc d) + X (continuousExitTime U 0 X).toNNReal ∉ U := continuousExitTime_not_mem hUo hσfin
      rw [zero_add] at hout
      exact hout
    · rw [← hσc, le_pathExitTime_iff]
      intro r hr
      rw [hYv, min_eq_left (hr.le.trans hσT)]
      exact mem_of_lt_pathExitTime (by rw [← hσc]; exact ENNReal.coe_lt_coe.2 hr)
  show stoppedPath U Y = stoppedPath U X
  unfold stoppedPath
  congr 1
  refine ContinuousMap.ext fun t => ?_
  rw [hexit, ← hσc, stopAt_coe_apply, stopAt_coe_apply, hYv, min_eq_left ((min_le_right _ _).trans hσT)]

end Target

end GMCTilings
