import LBMHigherDim.LBM.Bridge.Good
import LBMHigherDim.LBM.StartCont

/-!
# Theorem 5.15 (D3), part 1: measurable versions of the clock path on `[0,T]` (blueprint L2, proof of Thm 5.15 (D3))

* `clockVer ν T b ∈ C([0,T], ℝ)`: the clock path `(F_s)_{s ≤ T}` on `CauchyOn ν T`, `0` elsewhere; measurable
  (`measurable_clockVer`), `𝓕⁰_T`-invariant (`clockVer_stopPath`), equal to the statement's `clockOn ν T b` on
  `CauchyOn ν T` (`clockOn_eq_clockVer`) and to the clock part of `pathClockOn ν T b` (`snd_comp_pathClockOn`);
* `stretch T r g = g(· ∧ r)`: extension of a path on `[0,r]` to `[0,T]` (`E_η F` of the blueprint, `r = t − η`);
* `dist_clockVer_stretch_le`: on `CauchyOn ν T`, `‖F − F(· ∧ r)‖_∞ ≤ F_T − F_r = F_{T−r}(ω̂^T)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim.BridgeClock

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ} {ν : Measure (Euc d)}

/-- `[0,T] → [0,r]`, `s ↦ s ∧ r`. -/
def iccMin (T r : ℝ≥0) : C(Icc (0 : ℝ≥0) T, Icc (0 : ℝ≥0) r) :=
  ⟨fun s => ⟨min s.1 r, zero_le, min_le_right _ _⟩,
    Continuous.subtype_mk (continuous_subtype_val.min continuous_const) _⟩

/-- Extension of a path on `[0,r]` to `[0,T]`, constant after `r`. -/
def stretch (T r : ℝ≥0) {β : Type*} [TopologicalSpace β] (g : C(Icc (0 : ℝ≥0) r, β)) : C(Icc (0 : ℝ≥0) T, β) :=
  g.comp (iccMin T r)

theorem continuous_stretch (T r : ℝ≥0) {β : Type*} [TopologicalSpace β] :
    Continuous (stretch T r (β := β)) :=
  ContinuousMap.continuous_precomp _

@[simp] theorem stretch_apply (T r : ℝ≥0) {β : Type*} [TopologicalSpace β] (g : C(Icc (0 : ℝ≥0) r, β))
    (s : Icc (0 : ℝ≥0) T) : stretch T r g s = g ⟨min s.1 r, zero_le, min_le_right _ _⟩ := rfl

open Classical in
/-- The clock path on `[0,T]` on `CauchyOn ν T`, `0` elsewhere. -/
noncomputable def clockVer (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] (T : ℝ≥0) (b : BrownianPath d) :
    C(Icc (0 : ℝ≥0) T, ℝ) :=
  if h : CauchyOn ν T b then ⟨fun s => (pcafClock ν b s).toReal, h.continuous_restrict⟩ else 0

section Version

variable [IsLocallyFiniteMeasure ν]

theorem clockVer_apply {T : ℝ≥0} {b : BrownianPath d} (h : CauchyOn ν T b) (s : Icc (0 : ℝ≥0) T) :
    clockVer ν T b s = (pcafClock ν b s).toReal := by
  unfold clockVer; rw [dif_pos h]; rfl

open Classical in
theorem clockVer_apply_eq_ite (T : ℝ≥0) (b : BrownianPath d) (s : Icc (0 : ℝ≥0) T) :
    clockVer ν T b s = if CauchyOn ν T b then (pcafClock ν b s).toReal else 0 := by
  unfold clockVer; split_ifs <;> rfl

theorem measurable_clockVer (T : ℝ≥0) : Measurable (clockVer (d := d) ν T) := by
  classical
  refine ContinuousMap.measurable_iff_eval.2 fun s => ?_
  simp_rw [clockVer_apply_eq_ite]
  exact Measurable.ite (measurableSet_cauchyOn T) (PCAF.measurable_pcafClock _).ennreal_toReal measurable_const

theorem clockVer_stopPath (T : ℝ≥0) (b : BrownianPath d) : clockVer ν T (stopPath T b) = clockVer ν T b := by
  by_cases h : CauchyOn ν T b
  · have h' : CauchyOn ν T (stopPath T b) := (cauchyOn_stopPath T b).mpr h
    ext s
    rw [clockVer_apply h, clockVer_apply h', pcafClock_stopPath_of_le ν s.2.2 b]
  · have h' : ¬ CauchyOn ν T (stopPath T b) := fun hh => h ((cauchyOn_stopPath T b).mp hh)
    unfold clockVer; rw [dif_neg h, dif_neg h']

theorem clockOn_eq_clockVer {T : ℝ≥0} {b : BrownianPath d} (h : CauchyOn ν T b) : clockOn ν T b = clockVer ν T b := by
  unfold clockOn clockVer; rw [dif_pos h.continuous_restrict, dif_pos h]

theorem pathClockOn_apply {T : ℝ≥0} {b : BrownianPath d} (h : CauchyOn ν T b) (s : Icc (0 : ℝ≥0) T) :
    pathClockOn ν T b s = (b s, (pcafClock ν b s).toReal) := by
  have hc : Continuous fun s : Set.Icc (0 : ℝ≥0) T => (b s, (pcafClock ν b s).toReal) :=
    (b.continuous.comp continuous_subtype_val).prodMk h.continuous_restrict
  unfold pathClockOn; rw [dif_pos hc]; rfl

theorem snd_comp_pathClockOn {T : ℝ≥0} {b : BrownianPath d} (h : CauchyOn ν T b) :
    (ContinuousMap.snd).comp (pathClockOn ν T b) = clockVer ν T b := by
  ext s; simp [pathClockOn_apply h, clockVer_apply h]

/-- On `CauchyOn ν T`, `‖F − F(· ∧ r)‖_∞ ≤ F_T − F_r` on `[0,T]`. -/
theorem dist_clockVer_stretch_le {T r : ℝ≥0} (hrT : r ≤ T) {b : BrownianPath d} (h : CauchyOn ν T b) :
    dist (clockVer ν T b) (stretch T r (clockVer ν r b)) ≤ (pcafClock ν b T).toReal - (pcafClock ν b r).toReal := by
  have hr : CauchyOn ν r b := h.mono hrT
  have hmono := PCAF.monotone_pcafClock (ν := ν) b
  have hT := h.pcafClock_ne_top le_rfl
  have h0 : (pcafClock ν b r).toReal ≤ (pcafClock ν b T).toReal := ENNReal.toReal_mono hT (hmono hrT)
  refine (ContinuousMap.dist_le (sub_nonneg.mpr h0)).2 fun s => ?_
  rw [stretch_apply, clockVer_apply h, clockVer_apply hr, Real.dist_eq]
  rcases le_total s.1 r with hs | hs
  · simp only [min_eq_left hs, sub_self, abs_zero]
    exact sub_nonneg.mpr h0
  · simp only [min_eq_right hs]
    have h1 : (pcafClock ν b r).toReal ≤ (pcafClock ν b s).toReal := ENNReal.toReal_mono (h.pcafClock_ne_top s.2.2)
      (hmono hs)
    have h2 : (pcafClock ν b s).toReal ≤ (pcafClock ν b T).toReal := ENNReal.toReal_mono hT (hmono s.2.2)
    rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    linarith

/-- On `CauchyOn ν T`, `F_T − F_r = F_{T−r}(ω̂^T)` (real form). -/
theorem toReal_sub_eq_rev {T r : ℝ≥0} (hrT : r ≤ T) {b : BrownianPath d} (h : CauchyOn ν T b) :
    (pcafClock ν b T).toReal - (pcafClock ν b r).toReal = (pcafClock ν (revPath T b) (T - r)).toReal := by
  have e := h.pcafClock_add_rev hrT
  have hfin := ENNReal.add_ne_top.mp (e ▸ h.pcafClock_ne_top le_rfl)
  rw [e, ENNReal.toReal_add hfin.1 hfin.2]
  ring

end Version

end LBMHigherDim.BridgeClock
