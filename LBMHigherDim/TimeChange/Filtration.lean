import LBMHigherDim.TimeChange.Law
import LBMHigherDim.TimeChange.Progressive

/-!
# The time-change filtration `𝒢_t = 𝓕⁺_{C_t}` and the progressive process `Y` (blueprint L2A, Lemma L2A.1b (i), (ii))

For a locally finite `ν` with limsup clock `F = pcafClock ν`, for EVERY path:

* `tcFiltration ν`: `𝒢_t = 𝓕⁺_{C_t}` as a Mathlib filtration (Mathlib's `IsStoppingTime.measurableSpace` of the
  `𝓕⁺`-stopping time `C_t`); `measurableSet_tcFiltration_iff`: its sets are the prototype's `IsTimeChangeEvent`s;
* `tcY ν t ω = B_{C_t}` (`B_{default}` where `C_t = ∞`, Mathlib's `stoppedValue`): `𝒢_t`-measurable (`measurable_tcY`),
  right-continuous for every path (`continuousWithinAt_tcY`), hence `𝒢`-progressive (`isStronglyProgressive_tcY`, by the
  general lemma `isStronglyProgressive_of_rightContinuous`); `tcY = X` on `Λ*` (`tcY_eq_tcPath_of_mem`);
* `isRightContinuous_tcFiltration`: `𝒢` is right-continuous (Lemma L2A.1b(ii)), so optional times of `𝒢` are `𝒢`-stopping
  times (`isStoppingTime_tcFiltration_of_lt`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ} {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν]

theorem isStoppingTime_invClock_pcafClock (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] (t : ℝ≥0) :
    IsStoppingTime (pathFiltPlus d) (fun ω => invClock (pcafClock ν) ω t) :=
  isStoppingTime_invClock (PCAF.monotone_pcafClock (ν := ν)) (PCAF.measurable_pcafClock_pathSigma (ν := ν)) t

variable (ν) in
/-- `𝒢_t = 𝓕⁺_{C_t}` (Hypothesis L2A.1), `C_t = invClock (pcafClock ν) · t`, as a Mathlib filtration. -/
noncomputable def tcFiltration : Filtration ℝ≥0 (brownianPathMeasurableSpace d) where
  seq t := (isStoppingTime_invClock_pcafClock ν t).measurableSpace
  mono' _ _ hst := IsStoppingTime.measurableSpace_mono _ _ fun ω => monotone_invClock _ ω hst
  le' _ := IsStoppingTime.measurableSpace_le _

theorem tcFiltration_apply (t : ℝ≥0) :
    tcFiltration ν t = (isStoppingTime_invClock_pcafClock ν t).measurableSpace := rfl

/-- The sets of `𝒢_t` are the prototype's `IsTimeChangeEvent (pcafClock ν) t`. -/
theorem measurableSet_tcFiltration_iff (t : ℝ≥0) (E : Set (BrownianPath d)) :
    MeasurableSet[tcFiltration ν t] E ↔ IsTimeChangeEvent (pcafClock ν) t E := by
  rw [tcFiltration_apply, measurableSet_of_pathFiltPlus]
  rfl

/-! ### The process `Y` -/

variable (ν) in
/-- `Y_t = B_{C_t}` (`B` at Mathlib's default time where `C_t = ∞`; blueprint L2A.1b uses `B_0`, which is the same). -/
noncomputable def tcY (t : ℝ≥0) (ω : BrownianPath d) : Euc d :=
  stoppedValue (fun (s : ℝ≥0) (ω : BrownianPath d) => ω s) (fun ω => invClock (pcafClock ν) ω t) ω

theorem tcY_of_ne_top {t : ℝ≥0} {ω : BrownianPath d} (h : invClock (pcafClock ν) ω t ≠ ⊤) :
    tcY ν t ω = ω (invClock (pcafClock ν) ω t).toNNReal := by
  unfold tcY stoppedValue
  rw [untopA_eq_toNNReal h]

theorem tcY_eq_tcPath_of_mem {ω : BrownianPath d} (h : ω ∈ tcGoodSet ν) (t : ℝ≥0) :
    tcY ν t ω = (tcPath ν ω).path t := by
  rw [tcY_of_ne_top (invClock_ne_top_of_mem h t), tcPath_path_apply_of_mem h]

theorem measurable_tcY (t : ℝ≥0) : Measurable[tcFiltration ν t] (tcY ν t) :=
  measurable_stoppedValue_path (isStoppingTime_invClock_pcafClock ν t)

/-- `t ↦ Y_t(ω)` is right-continuous for every path (Lemma L2A.1b(i)). -/
theorem continuousWithinAt_tcY (ω : BrownianPath d) (t : ℝ≥0) :
    ContinuousWithinAt (fun s => tcY ν s ω) (Ici t) t := by
  by_cases ht : invClock (pcafClock ν) ω t = ⊤
  · have hc : ∀ s ∈ Ici t, invClock (pcafClock ν) ω s = ⊤ := fun s hs =>
      top_le_iff.1 (ht ▸ monotone_invClock _ ω hs)
    refine continuousWithinAt_const.congr (fun s hs => ?_) rfl
    simp only [tcY, stoppedValue, hc s hs, ht]
  · have hC := continuousWithinAt_invClock (A := pcafClock ν) ω t
    have hev : ∀ᶠ s in 𝓝[Ici t] t, invClock (pcafClock ν) ω s ≠ ⊤ :=
      (hC.eventually (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds ht)).mono fun s hs => hs
    have hlim : Tendsto (fun s => ω (invClock (pcafClock ν) ω s).toNNReal) (𝓝[Ici t] t)
        (𝓝 (ω (invClock (pcafClock ν) ω t).toNNReal)) :=
      (ω.continuous.tendsto _).comp ((ENNReal.tendsto_toNNReal ht).comp hC)
    show Tendsto (fun s => tcY ν s ω) (𝓝[Ici t] t) (𝓝 (tcY ν t ω))
    rw [tcY_of_ne_top ht]
    refine hlim.congr' ?_
    filter_upwards [hev] with s hs
    rw [tcY_of_ne_top hs]

/-- **`Y` is `𝒢`-progressively measurable** (Lemma L2A.1b(i)). -/
theorem isStronglyProgressive_tcY : IsStronglyProgressive (tcFiltration ν) (tcY ν) :=
  isStronglyProgressive_of_rightContinuous measurable_tcY fun ω t => continuousWithinAt_tcY ω t

/-! ### Right-continuity of `𝒢` (Lemma L2A.1b(ii)) -/

theorem tendsto_invClock_add (ω : BrownianPath d) (t : ℝ≥0) :
    Tendsto (fun n : ℕ => invClock (pcafClock ν) ω (t + 1 * (1 / 2) ^ (n + 1)))
      atTop (𝓝 (invClock (pcafClock ν) ω t)) := by
  have h1 : Tendsto (fun n : ℕ => t + 1 * ((1 : ℝ≥0) / 2) ^ (n + 1)) atTop (𝓝[≥] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => show t ≤ _ from le_self_add⟩
    have := tendsto_add_mul_half_pow t 1
    exact ENNReal.tendsto_coe.1 this
  exact (continuousWithinAt_invClock (A := pcafClock ν) ω t).tendsto.comp h1

/-- If `E ∈ 𝒢_s` for every `s > t`, then `E ∈ 𝒢_t`. -/
theorem measurableSet_tcFiltration_of_forall_gt {t : ℝ≥0} {E : Set (BrownianPath d)}
    (h : ∀ s > t, MeasurableSet[tcFiltration ν s] E) : MeasurableSet[tcFiltration ν t] E := by
  set w : ℕ → ℝ≥0 := fun n => t + 1 * (1 / 2) ^ (n + 1) with hw
  have hw_gt : ∀ n, t < w n := fun n => lt_add_of_pos_right _ (by positivity)
  rw [measurableSet_tcFiltration_iff]
  refine ⟨((measurableSet_tcFiltration_iff _ _).1 (h (w 0) (hw_gt 0))).1, ?_⟩
  refine measurableSet_inter_le_of_lt (T := fun ω => invClock (pcafClock ν) ω t) fun u _ => ?_
  have e : E ∩ {ω | invClock (pcafClock ν) ω t < u} =
      ⋃ n : ℕ, E ∩ {ω | invClock (pcafClock ν) ω (w n) < u} := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨hE, hlt⟩
      obtain ⟨n, hn⟩ := ((tendsto_invClock_add ω t).eventually (gt_mem_nhds hlt)).exists
      exact ⟨n, hE, hn⟩
    · rintro ⟨n, hE, hlt⟩
      exact ⟨hE, (monotone_invClock _ ω (hw_gt n).le).trans_lt hlt⟩
  rw [e]
  refine MeasurableSet.iUnion fun n => ?_
  have hτ := isStoppingTime_invClock_pcafClock ν (w n)
  have hE : MeasurableSet[hτ.measurableSpace] E := h (w n) (hw_gt n)
  have h2 : MeasurableSet[hτ.measurableSpace] (E ∩ {ω | invClock (pcafClock ν) ω (w n) < u}) :=
    hE.inter (hτ.measurableSet_lt' u)
  have h3 := h2.2 u
  rw [← pathFiltPlus_apply]
  convert h3 using 1
  ext ω
  simp only [mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨hE, hlt⟩; exact ⟨⟨hE, hlt⟩, hlt.le⟩
  · rintro ⟨⟨hE, hlt⟩, -⟩; exact ⟨hE, hlt⟩

/-- **`𝒢` is right-continuous** (Lemma L2A.1b(ii)). -/
instance isRightContinuous_tcFiltration : (tcFiltration ν).IsRightContinuous := by
  refine ⟨fun t => ?_⟩
  rw [Filtration.rightCont_eq_of_not_isMax _ (not_isMax t)]
  intro E hE
  simp only [MeasurableSpace.measurableSet_iInf] at hE
  exact measurableSet_tcFiltration_of_forall_gt hE

/-- Optional times of `𝒢` are `𝒢`-stopping times (Lemma L2A.1b(ii)). -/
theorem isStoppingTime_tcFiltration_of_lt {S : BrownianPath d → ℝ≥0∞}
    (hS : ∀ t : ℝ≥0, MeasurableSet[tcFiltration ν t] {ω | S ω < t}) : IsStoppingTime (tcFiltration ν) S :=
  isStoppingTime_of_measurableSet_lt_of_isRightContinuous hS

/-- The prototype's stopping-time hypothesis is Mathlib's `IsStoppingTime (tcFiltration ν)`. -/
theorem isStoppingTime_tcFiltration_iff {S : BrownianPath d → ℝ≥0∞} :
    IsStoppingTime (tcFiltration ν) S ↔ ∀ t : ℝ≥0, IsTimeChangeEvent (pcafClock ν) t {b | S b ≤ t} :=
  forall_congr' fun t => measurableSet_tcFiltration_iff t _

end LBMHigherDim
