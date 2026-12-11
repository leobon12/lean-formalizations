import LBMHigherDim.PCAF.Clock
import LBMHigherDim.PCAF.Potential
import LBMHigherDim.PCAF.EnergySup
import BouRabeeGwynne.StoppedBrownianMeasurable

/-!
# Killed mollified clocks (blueprint L2, proof of Theorem L2.10(a))

`killedClock ν ε R ω t = A^ε_{t ∧ τ_R}(ω)` (GMCTilings' `clockApprox`, `τ_R = exitBall R`). For every path it is finite,
continuous, nondecreasing, `0` at `0`, `𝓕⁰_t`-adapted, and additive before `τ_R`; its total mass is the occupation integral
`∫_0^{τ_R} (ν * ρ_ε)(B_s) ds`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim.PCAF

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ}

/-! ### Exit times of balls -/

theorem exitBall_eq_pathExitTime (R : ℝ) (ω : BrownianPath d) : exitBall R ω = pathExitTime (ball (0 : Euc d) R) ω := rfl

theorem measurable_exitBall (R : ℝ) : Measurable (exitBall (d := d) R) :=
  measurable_continuousExitTime isOpen_ball 0

theorem exitBall_le_of_not_mem {R : ℝ} {ω : BrownianPath d} {s : ℝ≥0} (hs : ω s ∉ ball (0 : Euc d) R) :
    exitBall R ω ≤ s :=
  continuousExitTime_le_of_not_mem (by simpa using hs)

theorem mem_ball_of_lt_exitBall {R : ℝ} {ω : BrownianPath d} {s : ℝ≥0} (hs : (s : ℝ≥0∞) < exitBall R ω) :
    ω s ∈ ball (0 : Euc d) R :=
  mem_of_lt_pathExitTime hs

theorem le_exitBall_of_forall {R : ℝ} {ω : BrownianPath d} {T : ℝ≥0∞}
    (h : ∀ s : ℝ≥0, (s : ℝ≥0∞) < T → ω s ∈ ball (0 : Euc d) R) : T ≤ exitBall R ω := by
  unfold exitBall pathExitTime continuousExitTime
  refine le_iInf fun s => ?_
  by_contra hlt
  exact s.2 (by simpa using h s.1 (lt_of_not_ge hlt))

theorem exitBall_not_mem {R : ℝ} {ω : BrownianPath d} (hfin : exitBall R ω ≠ ⊤) :
    ω (exitBall R ω).toNNReal ∉ ball (0 : Euc d) R := by
  have := continuousExitTime_not_mem (z := 0) (ω := ω) (isOpen_ball (x := (0 : Euc d)) (ε := R)) hfin
  simpa [exitBall, pathExitTime] using this

/-- The stopped path has the same exit time up to `t`. -/
theorem min_exitBall_stopPath (R : ℝ) (t : ℝ≥0) (ω : BrownianPath d) :
    min (t : ℝ≥0∞) (exitBall R (stopPath t ω)) = min (t : ℝ≥0∞) (exitBall R ω) := by
  apply le_antisymm
  · refine le_min (min_le_left _ _) ?_
    by_cases hτ : exitBall R ω ≤ t
    · have hfin : exitBall R ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hτ
      have hle : (exitBall R ω).toNNReal ≤ t := by
        rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin]; exact hτ
      have hout := exitBall_not_mem hfin
      refine min_le_of_right_le ?_
      have : exitBall R (stopPath t ω) ≤ (exitBall R ω).toNNReal :=
        exitBall_le_of_not_mem (by rwa [stopPath_apply, min_eq_left hle])
      rwa [ENNReal.coe_toNNReal hfin] at this
    · exact min_le_of_left_le (not_le.mp hτ).le
  · refine le_min (min_le_left _ _) ?_
    refine le_exitBall_of_forall fun s hs => ?_
    have hs1 : (s : ℝ≥0∞) < t := lt_of_lt_of_le hs (min_le_left _ _)
    have hs2 : (s : ℝ≥0∞) < exitBall R ω := lt_of_lt_of_le hs (min_le_right _ _)
    rw [stopPath_apply, min_eq_left (ENNReal.coe_le_coe.mp hs1.le)]
    exact mem_ball_of_lt_exitBall hs2

theorem stopTimeAt_eq_pw (R : ℝ) (t : ℝ≥0) (ω : BrownianPath d) :
    stopTimeAt R t ω = ParameterizedWalk.stopTimeAt (exitBall R) t ω := by
  unfold stopTimeAt ParameterizedWalk.stopTimeAt; rw [min_comm]

theorem stopTimeAt_le (R : ℝ) (t : ℝ≥0) (ω : BrownianPath d) : stopTimeAt R t ω ≤ t := by
  rw [stopTimeAt_eq_pw]; exact ParameterizedWalk.stopTimeAt_le _ _ _

theorem stopTimeAt_stopPath (R : ℝ) (t : ℝ≥0) (ω : BrownianPath d) :
    stopTimeAt R t (stopPath t ω) = stopTimeAt R t ω := by
  unfold stopTimeAt; rw [min_exitBall_stopPath]

theorem measurable_stopTimeAt (R : ℝ) (t : ℝ≥0) : Measurable (stopTimeAt (d := d) R t) :=
  ENNReal.measurable_toNNReal.comp (measurable_const.min (measurable_exitBall R))

theorem stopTimeAt_of_le {R : ℝ} {t : ℝ≥0} {ω : BrownianPath d} (h : exitBall R ω ≤ t) :
    stopTimeAt R t ω = (exitBall R ω).toNNReal := by
  unfold stopTimeAt; rw [min_eq_right h]

theorem stopTimeAt_of_ge {R : ℝ} {t : ℝ≥0} {ω : BrownianPath d} (h : (t : ℝ≥0∞) ≤ exitBall R ω) :
    stopTimeAt R t ω = t := by
  unfold stopTimeAt; rw [min_eq_left h]; simp

/-- Before `τ_R`, the stopped time is additive: `(t + s) ∧ τ = t + s ∧ τ∘θ_t`. -/
theorem stopTimeAt_add {R : ℝ} {t : ℝ≥0} {ω : BrownianPath d} (ht : (t : ℝ≥0∞) < exitBall R ω) (s : ℝ≥0) :
    stopTimeAt R (t + s) ω = t + stopTimeAt R s (shiftPath t ω) := by
  have hadd := add_pathExitTime_shiftPath ht
  rw [← exitBall_eq_pathExitTime, ← exitBall_eq_pathExitTime] at hadd
  unfold stopTimeAt
  rw [← hadd, ENNReal.coe_add, min_add_add_left, ENNReal.toNNReal_add ENNReal.coe_ne_top
    (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)), ENNReal.toNNReal_coe]

/-! ### The killed mollified clock -/

/-- `A^ε_{t ∧ τ_R}` as an `ℝ≥0∞`-valued path. -/
noncomputable def killedClock (ν : Measure (Euc d)) (ε R : ℝ) (ω : BrownianPath d) (t : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal (clockApprox ν ε ω (stopTimeAt R t ω))

variable {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {ε R : ℝ}

theorem killedClock_zero (ω : BrownianPath d) : killedClock ν ε R ω 0 = 0 := by
  unfold killedClock
  have : stopTimeAt R 0 ω = 0 := le_antisymm (stopTimeAt_le R 0 ω) bot_le
  rw [this, clockApprox_zero, ENNReal.ofReal_zero]

theorem monotone_killedClock (hε : 0 < ε) (ω : BrownianPath d) : Monotone (killedClock ν ε R ω) := by
  intro s t hst
  unfold killedClock
  refine ENNReal.ofReal_le_ofReal (monotone_clockApprox ν hε ω ?_)
  rw [stopTimeAt_eq_pw, stopTimeAt_eq_pw]
  exact ParameterizedWalk.stopTimeAt_mono _ hst ω

theorem continuous_killedClock (hε : 0 < ε) (ω : BrownianPath d) : Continuous (killedClock ν ε R ω) := by
  unfold killedClock
  refine ENNReal.continuous_ofReal.comp ((continuous_clockApprox ν hε ω).comp ?_)
  simp_rw [stopTimeAt_eq_pw]
  exact ParameterizedWalk.continuous_stopTimeAt _ ω

theorem killedClock_ne_top (ω : BrownianPath d) (t : ℝ≥0) : killedClock ν ε R ω t ≠ ⊤ := ENNReal.ofReal_ne_top

theorem measurable_killedClock (hε : 0 < ε) (t : ℝ≥0) : Measurable fun ω => killedClock ν ε R ω t := by
  have hj : Measurable (Function.uncurry fun (s : ℝ≥0) (ω : BrownianPath d) => clockApprox ν ε ω s) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => continuous_clockApprox ν hε ω)
      (fun s => measurable_clockApprox_path ν hε s)
  exact (hj.comp ((measurable_stopTimeAt R t).prodMk measurable_id)).ennreal_ofReal

theorem killedClock_stopPath (hε : 0 < ε) (t : ℝ≥0) (ω : BrownianPath d) :
    killedClock ν ε R (stopPath t ω) t = killedClock ν ε R ω t := by
  unfold killedClock
  rw [stopTimeAt_stopPath]
  congr 1
  refine clockApprox_congr ν hε _ fun u hu => ?_
  rw [stopPath_apply, min_eq_left (hu.trans (stopTimeAt_le R t ω))]

theorem measurable_killedClock_pathSigma (hε : 0 < ε) (t : ℝ≥0) :
    Measurable[pathSigma d t] fun ω => killedClock ν ε R ω t :=
  measurable_pathSigma_of_stop (measurable_killedClock hε t) fun ω => killedClock_stopPath hε t ω

/-- After `τ_R` the killed clock is constant. -/
theorem killedClock_of_le {t : ℝ≥0} {ω : BrownianPath d} (h : exitBall R ω ≤ t) :
    killedClock ν ε R ω t = ENNReal.ofReal (clockApprox ν ε ω (exitBall R ω).toNNReal) := by
  unfold killedClock; rw [stopTimeAt_of_le h]

theorem totalMass_killedClock_of_le (hε : 0 < ε) {t : ℝ≥0} {ω : BrownianPath d} (h : exitBall R ω ≤ t) :
    totalMass (killedClock ν ε R ω) = killedClock ν ε R ω t := by
  refine le_antisymm (iSup_le fun n => ?_) (le_totalMass (monotone_killedClock hε ω) t)
  rcases le_total (n : ℝ≥0) t with hn | hn
  · exact monotone_killedClock hε ω hn
  · rw [killedClock_of_le h, killedClock_of_le (h.trans (by exact_mod_cast hn))]

/-- **Additivity before `τ_R`**: `A_∞ = A_t + A_∞ ∘ θ_t` for `t < τ_R`. -/
theorem totalMass_killedClock_add (hε : 0 < ε) {t : ℝ≥0} {ω : BrownianPath d} (ht : (t : ℝ≥0∞) < exitBall R ω) :
    totalMass (killedClock ν ε R ω) = killedClock ν ε R ω t + totalMass (killedClock ν ε R (shiftPath t ω)) := by
  have hstep : ∀ s : ℝ≥0, killedClock ν ε R ω (t + s) = killedClock ν ε R ω t + killedClock ν ε R (shiftPath t ω) s := by
    intro s
    unfold killedClock
    rw [stopTimeAt_add ht, stopTimeAt_of_ge ht.le, clockApprox_add ν hε,
      ENNReal.ofReal_add (clockApprox_nonneg ν hε _ _) (clockApprox_nonneg ν hε _ _)]
  have hm := monotone_killedClock (ν := ν) (R := R) hε ω
  rw [← iSup_eq_totalMass hm, ← iSup_eq_totalMass (monotone_killedClock hε _), ENNReal.add_iSup]
  apply le_antisymm
  · refine iSup_le fun s => ?_
    calc killedClock ν ε R ω s ≤ killedClock ν ε R ω (t + s) := hm le_add_self
      _ = _ := hstep s
      _ ≤ _ := le_iSup (fun s => killedClock ν ε R ω t + killedClock ν ε R (shiftPath t ω) s) s
  · exact iSup_le fun s => (hstep s).symm.le.trans (le_iSup _ _)

/-- `A_∞ − A_t = 1{t < τ} A_∞ ∘ θ_t` for every path. -/
theorem totalMass_killedClock_sub (hε : 0 < ε) (t : ℝ≥0) (ω : BrownianPath d) :
    totalMass (killedClock ν ε R ω) - killedClock ν ε R ω t =
      if (t : ℝ≥0∞) < exitBall R ω then totalMass (killedClock ν ε R (shiftPath t ω)) else 0 := by
  split_ifs with ht
  · rw [totalMass_killedClock_add hε ht, ENNReal.add_sub_cancel_left (killedClock_ne_top ω t)]
  · rw [totalMass_killedClock_of_le hε (not_lt.mp ht), tsub_self]

theorem lt_exitBall_stopPath_iff (R : ℝ) (t : ℝ≥0) (ω : BrownianPath d) :
    (t : ℝ≥0∞) < exitBall R (stopPath t ω) ↔ (t : ℝ≥0∞) < exitBall R ω := by
  constructor
  · intro h
    have hmem : ∀ s : ℝ≥0, s ≤ t → ω s ∈ ball (0 : Euc d) R := by
      intro s hs
      have := mem_ball_of_lt_exitBall (lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hs) h)
      rwa [stopPath_apply, min_eq_left hs] at this
    have hle : (t : ℝ≥0∞) ≤ exitBall R ω :=
      le_exitBall_of_forall fun s hs => hmem s (ENNReal.coe_le_coe.mp hs.le)
    refine lt_of_le_of_ne hle fun heq => ?_
    have hfin : exitBall R ω ≠ ⊤ := heq ▸ ENNReal.coe_ne_top
    have := exitBall_not_mem hfin
    rw [← heq, ENNReal.toNNReal_coe] at this
    exact this (hmem t le_rfl)
  · intro h
    have : exitBall R (stopPath t ω) = ⊤ := by
      refine top_le_iff.mp (le_exitBall_of_forall fun s _ => ?_)
      rw [stopPath_apply]
      exact mem_ball_of_lt_exitBall (lt_of_le_of_lt (ENNReal.coe_le_coe.mpr (min_le_right s t)) h)
    rw [this]; exact ENNReal.coe_lt_top

theorem measurableSet_lt_exitBall (R : ℝ) (t : ℝ≥0) :
    MeasurableSet[pathSigma d t] {ω : BrownianPath d | (t : ℝ≥0∞) < exitBall R ω} := by
  have hS : MeasurableSet {ω : BrownianPath d | (t : ℝ≥0∞) < exitBall R ω} :=
    measurableSet_lt measurable_const (measurable_exitBall R)
  have e : {ω : BrownianPath d | (t : ℝ≥0∞) < exitBall R ω} =
      stopPath t ⁻¹' {ω : BrownianPath d | (t : ℝ≥0∞) < exitBall R ω} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, lt_exitBall_stopPath_iff]
  rw [e]
  exact measurable_stopPath_pathSigma t hS

/-- The total mass of the killed clock is the occupation integral `∫_0^{τ_R} (ν * ρ_ε)(B_s) ds`. -/
theorem totalMass_killedClock_eq (hε : 0 < ε) (ω : BrownianPath d) :
    totalMass (killedClock ν ε R ω) = ∫⁻ s in Ioi (0 : ℝ),
      (if ENNReal.ofReal s < exitBall R ω then ENNReal.ofReal (mollDens ν ε (ω s.toNNReal)) else 0) := by
  set f : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (mollDens ν ε (ω s.toNNReal)) with hf
  have hfm : Measurable f :=
    ((continuous_mollDens ν hε).measurable.comp ((ω.continuous.comp continuous_real_toNNReal).measurable)).ennreal_ofReal
  by_cases hτ : exitBall R ω = ⊤
  · have hK : ∀ n : ℕ, killedClock ν ε R ω n = ∫⁻ s, (Ioc (0 : ℝ) n).indicator f s := by
      intro n
      unfold killedClock
      rw [stopTimeAt_of_ge (by rw [hτ]; exact le_top), ofReal_clockApprox ν hε, lintegral_indicator measurableSet_Ioc]
      rfl
    have hg : (fun s : ℝ => if ENNReal.ofReal s < exitBall R ω then f s else 0) = f := by
      funext s; rw [hτ, if_pos ENNReal.ofReal_lt_top]
    rw [hg, ← lintegral_indicator measurableSet_Ioi]
    unfold totalMass
    simp_rw [hK]
    rw [← lintegral_iSup (fun n => hfm.indicator measurableSet_Ioc)]
    · refine lintegral_congr fun s => ?_
      by_cases hs : 0 < s
      · rw [Set.indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs)]
        obtain ⟨n, hn⟩ := exists_nat_ge s
        refine le_antisymm (iSup_le fun m : ℕ => Set.indicator_le_self (Ioc (0 : ℝ) m) f s) ?_
        exact le_iSup_of_le n (by rw [Set.indicator_of_mem (show s ∈ Ioc (0 : ℝ) n from ⟨hs, hn⟩)])
      · rw [Set.indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs)]
        exact le_antisymm (iSup_le fun m : ℕ => by rw [Set.indicator_of_notMem (fun h => hs h.1)]) bot_le
    · intro m n hmn s
      exact Set.indicator_le_indicator_of_subset (Ioc_subset_Ioc le_rfl (by exact_mod_cast hmn)) (fun _ => bot_le) s
  · set T : ℝ≥0 := (exitBall R ω).toNNReal with hT
    have hTe : (T : ℝ≥0∞) = exitBall R ω := ENNReal.coe_toNNReal hτ
    rw [totalMass_killedClock_of_le hε (t := T) hTe.ge, killedClock_of_le hTe.ge, ofReal_clockApprox ν hε]
    have hg : ∀ s ∈ Ioi (0 : ℝ), (if ENNReal.ofReal s < exitBall R ω then f s else 0) =
        (Iio (T : ℝ)).indicator f s := by
      intro s hs
      have hs0 : (0 : ℝ) < s := hs
      have hiff : ENNReal.ofReal s < exitBall R ω ↔ s < T := by
        rw [← hTe, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff']
        constructor
        · exact fun h => h.1
        · exact fun h => ⟨h, hs0.trans h⟩
      by_cases h : s < T
      · rw [Set.indicator_of_mem (show s ∈ Iio (T : ℝ) from h), if_pos (hiff.mpr h)]
      · rw [Set.indicator_of_notMem (show s ∉ Iio (T : ℝ) from h), if_neg (fun h' => h (hiff.mp h'))]
    rw [setLIntegral_congr_fun measurableSet_Ioi hg, setLIntegral_indicator measurableSet_Iio, inter_comm, Ioi_inter_Iio,
      setLIntegral_congr Ioo_ae_eq_Ioc]

end LBMHigherDim.PCAF
