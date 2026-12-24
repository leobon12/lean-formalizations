import ChargeContinuity.CanNoDet
import ChargeContinuity.StatementCheckAssignment

/-!
# The median of `T(D_h)`

* `measurable_shellCrossing`: `T` is a Borel function of the metric.
* `lowerMedian_unique`: `Med T(D_h)` is the same for all pinned fields `h` on all probability spaces.
* `lowerMedian_pos`, `lowerMedian_lt_top`: the median of an almost surely positive, finite variable is positive, finite.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric AllChargeCovariance StrongConfluence
open scoped Distributions ENNReal

namespace ChargeContinuity.CanNo

variable {d : ℕ}

/-! ### Borel; the median -/

theorem measurable_shellCrossing : Measurable (shellCrossing (d := d)) := by
  have hr : 0 ≤ rho d := by unfold rho; positivity
  have h1 := NonposCharge.measurable_setDist_epigraph (isCompact_cube (d := d) hr) (isCompact_frontier_cube (r := 2 * rho d) (mul_nonneg zero_le_two hr))
  have h2 := LSCMetric.measurable_toEpigraph (α := Space d)
  have h3 : shellCrossing (d := d) = (fun F : NonposCharge.LSC d => NonposCharge.setDist F (cube d (rho d)) (frontier (cube d (2 * rho d)))) ∘ LSCMetric.toEpigraph := rfl
  rw [h3]
  exact @Measurable.comp _ _ _ _ (borel _) _ _ _ h1 h2

section Median
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → ℝ≥0∞}

theorem lowerMedian_pos (hY : AEMeasurable Y P) (h : ∀ᵐ ω ∂P, 0 < Y ω) : 0 < lowerMedian P Y := by
  refine pos_iff_ne_zero.2 fun h0 => ?_
  have h1 := ST.lowerMedian_spec P hY
  have h2 : P {ω | Y ω ≤ lowerMedian P Y} = 0 := by
    rw [h0]; refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 h); exact not_lt.2 hω
  rw [h2] at h1; simp at h1

theorem lowerMedian_lt_top (h : ∀ᵐ ω ∂P, Y ω < ∞) : lowerMedian P Y < ∞ := by
  refine lt_top_iff_ne_top.2 fun h0 => ?_
  have h1 := ST.lowerMedian_lt P Y
  rw [h0, prob_compl_eq_zero_iff₀ (s := {ω | Y ω < ∞}) (NullMeasurableSet.of_compl (NullMeasurableSet.of_null (ae_iff.1 h))) |>.1 (ae_iff.1 h)] at h1
  exact absurd h1 (by simp)

omit [IsProbabilityMeasure P] in
theorem lowerMedian_congr {Z : Ω → ℝ≥0∞} (h : Y =ᵐ[P] Z) : lowerMedian P Y = lowerMedian P Z := by
  have : ∀ a, P {ω | Y ω ≤ a} = P {ω | Z ω ≤ a} := fun a => measure_congr (h.mono fun ω hω => propext (by change Y ω ≤ a ↔ Z ω ≤ a; rw [hω]))
  simp only [lowerMedian, this]

end Median

/-- `ω ↦ T(D(h ω))` is measurable. -/
theorem measurable_crossing {D : Distr d → LSCMetric (Space d)} (hD : Measurable[cylinder ⊤] D) {Ω : Type*} [MeasurableSpace Ω] {h : Ω → Distr d} (hh : Measurable[_, cylinder ⊤] h) :
    Measurable fun ω => shellCrossing (D (h ω)) := measurable_shellCrossing.comp (hD.comp hh)

/-- **The lower median of `T(D_h)` does not depend on the probability space**, for every Borel map `D` and all fields `h`, `h'` pinned on the unit sphere. -/
theorem lowerMedian_unique (hd : 2 ≤ d) {D : Distr d → LSCMetric (Space d)} (hD : Measurable[cylinder ⊤] D) {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {h : Ω → Distr d} {h' : Ω' → Distr d} (hh : IsSpherePinnedField h P) (hh' : IsSpherePinnedField h' P') :
    lowerMedian P (fun ω => shellCrossing (D (h ω))) = lowerMedian P' fun ω => shellCrossing (D (h' ω)) := by
  have hS : ∀ a, MeasurableSet {g | shellCrossing (D g) ≤ a} := fun a => (measurable_shellCrossing.comp hD) measurableSet_Iic
  have key : ∀ a, P {ω | shellCrossing (D (h ω)) ≤ a} = P' {ω | shellCrossing (D (h' ω)) ≤ a} := fun a =>
    (Measure.map_apply hh.field.measurable (hS a)).symm.trans ((congrArg (fun μ : Measure (Distr d) => μ {g | shellCrossing (D g) ≤ a}) (ST.spherePinned_law_unique hd hh hh')).trans (Measure.map_apply hh'.field.measurable (hS a)))
  simp only [lowerMedian, key]

end ChargeContinuity.CanNo
