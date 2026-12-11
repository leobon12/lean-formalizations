import PositiveQMetric.Metric.Weighted

/-!
# Extended-metric path comparisons in SV-16

Partition-supremum adapters needed by SV-16.12–14, Proposition 13.19,
paper pp. 68–69, text lines 3654–3671. These specialize the generic
`HigherDimLQGMetric` partition calculus to the shared `ExtMetric` carrier;
they make no ambient-continuity or global-finiteness assumption.
-/

set_option autoImplicit false
noncomputable section

open Set
open scoped ENNReal
open LQGMetric.MetricGeometry HigherDimLQGMetric

namespace PositiveQMetric

variable {X : Type*}

/-- Express the shared metric length using the generic distance-function calculus. -/
theorem s16_len_eq_curveLengthWith (D : ExtMetric X) (P : ℝ → X) (a b : ℝ) :
    D.len P a b = curveLengthWith (fun x y => D (x, y)) P a b := by
  rw [ExtMetric.len, ← curveLengthWith_edist]
  rfl

/-- Pointwise upper comparison implies upper comparison of actual lengths. -/
theorem s16_len_le_mul (D E : ExtMetric X) (C : ℝ≥0∞)
    (h : ∀ x y, E (x, y) ≤ C * D (x, y)) (P : ℝ → X) (a b : ℝ) :
    E.len P a b ≤ C * D.len P a b := by
  rw [s16_len_eq_curveLengthWith, s16_len_eq_curveLengthWith,
    ← curveLengthWith_const_mul]
  exact curveLengthWith_mono fun u v _ _ _ => h (P u) (P v)

/-- Pointwise lower comparison implies lower comparison of actual lengths. -/
theorem s16_mul_len_le (D E : ExtMetric X) (c : ℝ≥0∞)
    (h : ∀ x y, c * D (x, y) ≤ E (x, y)) (P : ℝ → X) (a b : ℝ) :
    c * D.len P a b ≤ E.len P a b := by
  rw [s16_len_eq_curveLengthWith, s16_len_eq_curveLengthWith,
    ← curveLengthWith_const_mul]
  exact curveLengthWith_mono fun u v _ _ _ => h (P u) (P v)

/-- The same path and weight have the same lower Darboux weight factor,
even when the distance functions have different induced topologies. -/
theorem s16_weightedLen_partition (D : ExtMetric X) (w : X → ℝ)
    (P : ℝ → X) (a b : ℝ) :
    D.weightedLen w P a b =
      partitionSup (fun u v => infAlong w P u v * D.len P u v) a b := rfl

/-- `E ≤ C D` implies the weighted comparison on every path, including
infinite lengths, using the actual shared weighted-length definition. -/
theorem s16_weightedLen_le_mul (D E : ExtMetric X) (C : ℝ≥0∞)
    (h : ∀ x y, E (x, y) ≤ C * D (x, y)) (w : X → ℝ)
    (P : ℝ → X) (a b : ℝ) :
    E.weightedLen w P a b ≤ C * D.weightedLen w P a b := by
  rw [s16_weightedLen_partition, s16_weightedLen_partition, ← partitionSup_const_mul]
  apply partitionSup_mono
  intro u v _ _ _
  rw [mul_left_comm]
  exact mul_le_mul' le_rfl (s16_len_le_mul D E C h P u v)

/-- `c D ≤ E` implies the weighted lower comparison on every path. -/
theorem s16_mul_weightedLen_le (D E : ExtMetric X) (c : ℝ≥0∞)
    (h : ∀ x y, c * D (x, y) ≤ E (x, y)) (w : X → ℝ)
    (P : ℝ → X) (a b : ℝ) :
    c * D.weightedLen w P a b ≤ E.weightedLen w P a b := by
  rw [s16_weightedLen_partition, s16_weightedLen_partition, ← partitionSup_const_mul]
  apply partitionSup_mono
  intro u v _ _ _
  rw [mul_left_comm]
  exact mul_le_mul' le_rfl (s16_mul_len_le D E c h P u v)

/-- A lower weight bound controls the original length of a local original arm
from its weighted length, without bounding any subsequently inserted path. -/
theorem s16_local_arm_bound (D E : ExtMetric X) {C lam A : ℝ}
    (hC : 0 ≤ C) (hlam : 0 < lam)
    (hED : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (w : X → ℝ) (P : ℝ → X) {a b : ℝ} (hab : a ≤ b)
    (hw : ∀ t ∈ Icc a b, lam ≤ w (P t))
    (hspan : D.weightedLen w P a b ≤ ENNReal.ofReal A) :
    E.len P a b ≤ ENNReal.ofReal (C * A / lam) := by
  have hlo : ENNReal.ofReal lam * D.len P a b ≤ ENNReal.ofReal A := by
    exact (ofReal_mul_curveLength_le_weightedLength
      (P := D.pt ∘ P) (w := w ∘ D.val) hab hw).trans hspan
  have hlen : D.len P a b ≤ ENNReal.ofReal A / ENNReal.ofReal lam := by
    exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hlam).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr (by simpa only [mul_comm] using hlo)
  calc
    E.len P a b ≤ ENNReal.ofReal C * D.len P a b := s16_len_le_mul D E _ hED P a b
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal A / ENNReal.ofReal lam) :=
      mul_le_mul' le_rfl hlen
    _ = ENNReal.ofReal (C * A / lam) := by
      rw [← ENNReal.ofReal_div_of_pos hlam, ← ENNReal.ofReal_mul hC, mul_div_assoc]

end PositiveQMetric
