import PositiveQMetric.Metric.Length
import HigherDimLQGMetric.Metric.Reparam
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Tactic

/-!+# The actual arclength measure on a rectifiable arm's parameter

SV-08.1–2, Lemma 8.1, paper text lines 1652–1672.
This is the Stieltjes measure of the continuous cumulative metric length,
restricted to the arm's parameter interval. It counts repeated traversals.
No derivative of an arbitrary continuous parametrization is used.
-/

noncomputable section
open Set MeasureTheory Topology
open LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

variable {X : Type*} [EMetricSpace X]

/-- The cumulative metric length, extended constantly beyond its parameter
interval. Continuity of finite variation supplies the Stieltjes regularity. -/
def curveArclengthClock (P : ℝ → X) {a b : ℝ} (hab : a ≤ b)
    (hP : ContinuousOn P (Icc a b)) (hL : curveLength P a b ≠ ⊤) :
    StieltjesFunction ℝ where
  toFun t := variationOnFromTo P (Icc a b) a (projIcc a b hab t)
  mono' := by
    have hbv : BoundedVariationOn P (Icc a b) := hL
    have hm := variationOnFromTo.monotoneOn hbv.locallyBoundedVariationOn
      (show a ∈ Icc a b from ⟨le_rfl, hab⟩)
    intro s t hst
    exact hm (projIcc a b hab s).property (projIcc a b hab t).property
      (monotone_projIcc hab hst)
  right_continuous' := by
    have hc := HigherDimLQGMetric.continuousOn_variationOnFromTo hab hP hL
    have hglobal : Continuous (fun t : ℝ =>
        variationOnFromTo P (Icc a b) a (projIcc a b hab t)) :=
      hc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        (fun t => (projIcc a b hab t).property)
    intro x
    exact hglobal.continuousAt.continuousWithinAt

theorem curveArclengthClock_on_interval (P : ℝ → X) {a b : ℝ} (hab : a ≤ b)
    (hP : ContinuousOn P (Icc a b)) (hL : curveLength P a b ≠ ⊤)
    {t : ℝ} (ht : t ∈ Icc a b) :
    curveArclengthClock P hab hP hL t = (curveLength P a t).toReal := by
  change variationOnFromTo P (Icc a b) a (projIcc a b hab t) = _
  rw [projIcc_of_mem hab ht, variationOnFromTo.eq_of_le _ _ ht.1,
    inter_eq_right.mpr (Icc_subset_Icc le_rfl ht.2)]
  rfl

/-- Arclength on the parameter interval, rather than Hausdorff measure of the
curve image; this distinction preserves multiplicity under backtracking. -/
def curveArclengthMeasure (P : ℝ → X) {a b : ℝ} (hab : a ≤ b)
    (hP : ContinuousOn P (Icc a b)) (hL : curveLength P a b ≠ ⊤) : Measure ℝ :=
  (curveArclengthClock P hab hP hL).measure.restrict (Ioc a b)

theorem curveArclengthMeasure_univ (P : ℝ → X) {a b : ℝ} (hab : a ≤ b)
    (hP : ContinuousOn P (Icc a b)) (hL : curveLength P a b ≠ ⊤) :
    curveArclengthMeasure P hab hP hL univ = curveLength P a b := by
  rw [curveArclengthMeasure, Measure.restrict_apply_univ, StieltjesFunction.measure_Ioc,
    curveArclengthClock_on_interval P hab hP hL ⟨hab, le_rfl⟩,
    curveArclengthClock_on_interval P hab hP hL ⟨le_rfl, hab⟩,
    curveLength_self, ENNReal.toReal_zero, sub_zero, ENNReal.ofReal_toReal hL]

/-- Each selected half-open time piece has precisely its actual metric
subpath length. Endpoints carry no arclength. -/
theorem curveArclengthMeasure_Ioc (P : ℝ → X) {a b : ℝ} (hab : a ≤ b)
    (hP : ContinuousOn P (Icc a b)) (hL : curveLength P a b ≠ ⊤)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    curveArclengthMeasure P hab hP hL (Ioc s t) = curveLength P s t := by
  have hsub : Ioc s t ⊆ Ioc a b := fun u hu =>
    ⟨hs.1.trans_lt hu.1, hu.2.trans ht.2⟩
  have hLs : curveLength P a s ≠ ⊤ := ne_top_of_le_ne_top hL
    (curveLength_mono P le_rfl hs.2)
  have hLst : curveLength P s t ≠ ⊤ := ne_top_of_le_ne_top hL
    (curveLength_mono P hs.1 ht.2)
  have hadd := congrArg ENNReal.toReal (curveLength_add P hs.1 hst)
  rw [ENNReal.toReal_add hLs hLst] at hadd
  rw [curveArclengthMeasure, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr hsub, StieltjesFunction.measure_Ioc,
    curveArclengthClock_on_interval P hab hP hL ht,
    curveArclengthClock_on_interval P hab hP hL hs,
    show (curveLength P a t).toReal - (curveLength P a s).toReal =
      (curveLength P s t).toReal by linarith,
    ENNReal.ofReal_toReal hLst]

end PositiveQMetric

#print axioms PositiveQMetric.curveArclengthMeasure_Ioc
#print axioms PositiveQMetric.curveArclengthMeasure_univ
