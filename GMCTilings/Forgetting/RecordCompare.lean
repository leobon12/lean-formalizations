import GMCTilings.Forgetting.Tail
import GMCTilings.Cone.Palm

/-!
# The truncated record measure (Step 1 of Theorem 2.4)

`stopLow R S` is `S` made flat before `-R`. Its record measure `ν^R` on `(0,1]` depends only on `S|_{[-R,1]}`. On the event that the level at time `0` is reached after `-R`, the two measures
agree on `(0,1]`, and that event has probability tending to `1`, because `S_t - κt → +∞` as `t → -∞`. This replaces the ordering `ν ≤ ν^R` of T2.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
open GMCTilings.Cone

namespace GMCTilings.Forgetting

variable {κ : ℝ} {S : C(ℝ, ℝ)}

/-- `S`, flat before `-R`. -/
def stopLow (R : ℝ) (S : C(ℝ, ℝ)) : C(ℝ, ℝ) := ⟨fun t => S (max t (-R)), by fun_prop⟩

lemma stopLow_apply_of_le {R t : ℝ} (S : C(ℝ, ℝ)) (h : -R ≤ t) : stopLow R S t = S t := by
  show S (max t (-R)) = S t
  rw [max_eq_left h]

lemma measurable_stopLow (R : ℝ) : Measurable (stopLow R) :=
  ContinuousMap.measurable_iff_eval.2 fun _ => ContinuousMap.measurable_eval _

lemma IsSublinear.stopLow (hS : IsSublinear S) (R : ℝ) : IsSublinear (stopLow R S) := fun ε hε => by
  obtain ⟨C, hC⟩ := hS ε hε
  refine ⟨ε * |R| + C, fun t => (hC _).trans ?_⟩
  have : |max t (-R)| ≤ |t| + |R| := by
    rcases le_total t (-R) with h | h
    · rw [max_eq_right h, abs_neg]; linarith [abs_nonneg t]
    · rw [max_eq_left h]; linarith [abs_nonneg R]
  nlinarith

lemma drift_stopLow_ge (hκ : 0 < κ) {R : ℝ} (S : C(ℝ, ℝ)) (u : ℝ) : drift κ S (max u (-R)) ≤ drift κ (stopLow R S) u := by
  show S (max u (-R)) - κ * max u (-R) ≤ S (max u (-R)) - κ * u
  have : u ≤ max u (-R) := le_max_left _ _
  nlinarith

/-- The levels at time `0` agree for `R` large. -/
theorem eventually_recordLevel_stopLow (hκ : 0 < κ) (hS : IsSublinear S) :
    ∀ᶠ R : ℝ in atTop, recordLevel κ (stopLow R S) 0 = recordLevel κ S 0 := by
  obtain ⟨s, hs, hmin⟩ := exists_isMin_drift hκ hS 0
  filter_upwards [eventually_ge_atTop (-s)] with R hR
  have hsR : -R ≤ s := by linarith
  have e1 : recordLevel κ S 0 = -drift κ S s := recordLevel_eq_of hmin ⟨s, hs, rfl⟩
  rw [e1]
  refine recordLevel_eq_of (fun u hu => ?_) ⟨s, hs, ?_⟩
  · refine (hmin _ ?_).trans (drift_stopLow_ge hκ S u)
    exact max_le hu (by linarith)
  · show stopLow R S s - κ * s = S s - κ * s
    rw [stopLow_apply_of_le S hsR]

/-- If the levels agree at `0`, they agree on `[0, ∞)`. -/
theorem recordLevel_stopLow_eq (hκ : 0 < κ) (hS : IsSublinear S) {R : ℝ} (hR : 0 ≤ R)
    (h0 : recordLevel κ (stopLow R S) 0 = recordLevel κ S 0) {t : ℝ} (ht : 0 ≤ t) :
    recordLevel κ (stopLow R S) t = recordLevel κ S t := by
  have hS' := IsSublinear.stopLow hS R
  obtain ⟨s, hs, hmin⟩ := exists_isMin_drift hκ hS t
  obtain ⟨s₀, hs₀, hmin₀⟩ := exists_isMin_drift hκ hS 0
  obtain ⟨s', hs', hmin'⟩ := exists_isMin_drift hκ hS' 0
  have e0 : recordLevel κ S 0 = -drift κ S s₀ := recordLevel_eq_of hmin₀ ⟨s₀, hs₀, rfl⟩
  have e0' : recordLevel κ (stopLow R S) 0 = -drift κ (stopLow R S) s' := recordLevel_eq_of hmin' ⟨s', hs', rfl⟩
  have hsame : drift κ (stopLow R S) s' = drift κ S s₀ := by
    rw [e0, e0'] at h0
    linarith
  have heq : ∀ u, 0 ≤ u → drift κ (stopLow R S) u = drift κ S u := fun u hu => by
    show stopLow R S u - κ * u = S u - κ * u
    rw [stopLow_apply_of_le S (by linarith)]
  have e1 : recordLevel κ S t = -drift κ S s := recordLevel_eq_of hmin ⟨s, hs, rfl⟩
  rw [e1]
  rcases le_total 0 s with hs0 | hs0
  · refine recordLevel_eq_of (fun u hu => ?_) ⟨s, hs, heq s hs0⟩
    rcases le_total 0 u with hu0 | hu0
    · rw [heq u hu0]; exact hmin u hu
    · have h1 := hmin' u hu0
      have h2 := hmin s₀ (hs₀.trans ht)
      linarith
  · have h3 : drift κ S s = drift κ S s₀ := le_antisymm (hmin s₀ (hs₀.trans ht)) (hmin₀ s hs0)
    rw [h3]
    refine recordLevel_eq_of (fun u hu => ?_) ⟨s', hs'.trans ht, hsame⟩
    rcases le_total 0 u with hu0 | hu0
    · rw [heq u hu0, ← h3]; exact hmin u hu
    · rw [← hsame]; exact hmin' u hu0

/-- If the levels agree at `0`, the record measures agree on `(0, 1]`. -/
theorem recordMeasure_restrict_eq (hκ : 0 < κ) (hS : IsSublinear S) {R : ℝ} (hR : 0 ≤ R)
    (h0 : recordLevel κ (stopLow R S) 0 = recordLevel κ S 0) :
    (recordMeasure κ (stopLow R S)).restrict (Ioc 0 1) = (recordMeasure κ S).restrict (Ioc 0 1) := by
  have hS' := IsSublinear.stopLow hS R
  have hfin : IsFiniteMeasure ((recordMeasure κ (stopLow R S)).restrict (Ioc 0 1)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, recordMeasure_Ioc hκ hS']
    exact ENNReal.ofReal_lt_top
  refine Measure.ext_of_Ioc _ _ fun a b _ => ?_
  rw [Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioc]
  by_cases hb : a ⊔ 0 < b ⊓ 1
  · have h1 : 0 ≤ a ⊔ 0 := le_max_right _ _
    rw [recordMeasure_Ioc hκ hS', recordMeasure_Ioc hκ hS, recordLevel_stopLow_eq hκ hS hR h0 h1,
      recordLevel_stopLow_eq hκ hS hR h0 (h1.trans hb.le)]
  · rw [Ioc_eq_empty hb]
    simp

/-- The mass on `(0, 1]`. -/
theorem recordMeasure_Ioc_le (hκ : 0 < κ) (hS : IsSublinear S) {b : ℝ} (hb : ∀ u ∈ Icc (0 : ℝ) 1, |S u| ≤ b) :
    recordMeasure κ S (Ioc 0 1) ≤ ENNReal.ofReal (κ + 2 * b) := by
  rw [recordMeasure_Ioc hκ hS]
  refine ENNReal.ofReal_le_ofReal ?_
  obtain ⟨s, hs, hmin⟩ := exists_isMin_drift hκ hS 1
  obtain ⟨s₀, hs₀, hmin₀⟩ := exists_isMin_drift hκ hS 0
  have e1 : recordLevel κ S 1 = -drift κ S s := recordLevel_eq_of hmin ⟨s, hs, rfl⟩
  have e0 : recordLevel κ S 0 = -drift κ S s₀ := recordLevel_eq_of hmin₀ ⟨s₀, hs₀, rfl⟩
  rw [e1, e0]
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 0 ⟨le_rfl, zero_le_one⟩)
  have h00 := hmin₀ 0 le_rfl
  rcases le_total s 0 with h | h
  · have := hmin₀ s h
    have h2 := hmin s₀ (hs₀.trans zero_le_one)
    nlinarith
  · have h3 := abs_le.1 (hb s ⟨h, hs⟩)
    have h4 := abs_le.1 (hb 0 ⟨le_rfl, zero_le_one⟩)
    have h5 : drift κ S 0 = S 0 := by simp [drift]
    have h6 : drift κ S s = S s - κ * s := rfl
    rw [h5] at h00
    rw [h6]
    nlinarith

end GMCTilings.Forgetting
