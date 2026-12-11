import PositiveQMetric.S13.Cubical
import PositiveQMetric.Metric.Weighted

/-!
# Local geometry after continuous Weyl perturbations

Blueprint SV-13.11–SV-13.12, paper Lemmas 13.1–13.2, text lines 2813–2830.
Continuous positive weighting preserves the map from metric to Euclidean
points. This gives the local curve and trimming facts for fine fields without
asserting global completeness of an arbitrary unbounded Weyl perturbation.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal

namespace PositiveQMetric.S13

/-- An ambient-continuous positive weight preserves the continuity of the
map from metric points to ambient points. -/
theorem continuous_val_of_weighted {X : Type*} [TopologicalSpace X]
    (D E : LSCMetric X) (hval : Continuous D.toExtMetric.val)
    (w : X → ℝ) (hw : Continuous w) (hpos : ∀ x, 0 < w x)
    (heq : ∀ x y, E (x, y) = D.toExtMetric.weightedDistOn w univ (x, y)) :
    Continuous E.toExtMetric.val := by
  have hweight : Continuous (w ∘ D.toExtMetric.val) := hw.comp hval
  have hE : E.toExtMetric = D.toExtMetric.weighted w hweight hpos :=
    ExtMetric.ext (fun p => heq p.1 p.2)
  rw [hE]
  exact hval.comp (D.toExtMetric.continuous_from_weighted w hweight hpos)

/-- Every metric curve, and hence every finite curve, in such a weighted
metric is ambient-continuous. -/
theorem weightedCurve_continuous {X : Type*} [TopologicalSpace X]
    (D E : LSCMetric X) (hval : Continuous D.toExtMetric.val)
    (w : X → ℝ) (hw : Continuous w) (hpos : ∀ x, 0 < w x)
    (heq : ∀ x y, E (x, y) = D.toExtMetric.weightedDistOn w univ (x, y))
    {P : ℝ → X} {a b : ℝ} (hP : E.toExtMetric.IsCurve P a b) :
    ContinuousOn P (Icc a b) :=
  (continuous_val_of_weighted D E hval w hw hpos heq).comp_continuousOn hP.2

/-- SV-13.11's local weighted trimming extension, used for unpinned fine
fields in SV-13.12. -/
theorem weighted_cross_eq_internalCross {d : ℕ}
    (D E : LSCMetric (Space d)) (hval : Continuous D.toExtMetric.val)
    (w : Space d → ℝ) (hw : Continuous w) (hpos : ∀ x, 0 < w x)
    (heq : ∀ x y, E (x, y) = D.toExtMetric.weightedDistOn w univ (x, y))
    (hL : E.toExtMetric.IsLength) (z : Space d) {a b : ℝ} (hab : a < b)
    (U : Set (Space d)) (hU : HigherDimLFPP.DGZ.cbox z b \ HigherDimLFPP.DGZ.obox z a ⊆ U) :
    cross E.toExtMetric z a b = internalCross E.toExtMetric U z a b :=
  cross_eq_internalCross E hL (fun hP _ => weightedCurve_continuous D E hval w hw hpos heq hP)
    z hab U hU

end PositiveQMetric.S13

#print axioms PositiveQMetric.S13.continuous_val_of_weighted
#print axioms PositiveQMetric.S13.weightedCurve_continuous
#print axioms PositiveQMetric.S13.weighted_cross_eq_internalCross
