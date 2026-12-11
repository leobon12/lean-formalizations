import PositiveQMetric.Metric.LowerSemicontinuous

/-!
# Compact separation for extended metrics

Blueprint SV-13.6, paper Lemma 13.1, text lines 2793–2794 and 2808–2810.
Only separation and ambient lower semicontinuity are used. Empty infima and
infinite minima retain their literal extended nonnegative values.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal

namespace PositiveQMetric.S13

/-- SV-13.6: a compact family of distinct endpoint pairs has positive cost. -/
theorem compactSeparated_pos {X : Type*} [TopologicalSpace X]
    (D : LSCMetric X) {K : Set (X × X)} (hK : IsCompact K)
    (hoff : ∀ p ∈ K, p.1 ≠ p.2) :
    0 < ⨅ p : K, D p.1 := by
  by_cases hne : K.Nonempty
  · obtain ⟨p, hp, hmin⟩ :=
      (D.lowerSemicontinuous.lowerSemicontinuousOn K).exists_isMinOn hne hK
    have hpos : 0 < D p := pos_iff_ne_zero.mpr fun hz =>
      hoff p hp ((D.toExtMetric.eq_zero_iff p.1 p.2).mp hz)
    exact hpos.trans_le (le_iInf fun q => hmin q.2)
  · have hempty : IsEmpty K := ⟨fun p => hne ⟨p, p.2⟩⟩
    let := hempty
    simp

/-- SV-13.6: the ambient infimum between disjoint compact sets is positive. -/
theorem compactSetDist_pos {X : Type*} [TopologicalSpace X]
    (D : LSCMetric X) {K₁ K₂ : Set X} (h₁ : IsCompact K₁) (h₂ : IsCompact K₂)
    (hdis : Disjoint K₁ K₂) :
    0 < ⨅ (x ∈ K₁) (y ∈ K₂), D (x, y) := by
  have hp := compactSeparated_pos D (h₁.prod h₂) (fun p hp heq =>
    Set.disjoint_left.mp hdis hp.1 (heq ▸ hp.2))
  apply hp.trans_le
  refine le_iInf fun x => le_iInf fun hx => le_iInf fun y => le_iInf fun hy => ?_
  exact iInf_le (fun p : K₁ ×ˢ K₂ => D p.1) ⟨(x, y), hx, hy⟩

/-- SV-13.6: on a compact set every positive ambient separation has positive
metric cost. The separated-pair set is allowed to be empty. -/
theorem compactSeparation_pos {X : Type*} [MetricSpace X]
    (D : LSCMetric X) {K : Set X} (hK : IsCompact K) {a : ℝ} (ha : 0 < a) :
    0 < ⨅ p : {p : X × X | p.1 ∈ K ∧ p.2 ∈ K ∧ a ≤ dist p.1 p.2}, D p.1 := by
  apply compactSeparated_pos D
  · convert (hK.prod hK).inter_right
      (isClosed_le (continuous_const (y := a)) (continuous_dist : Continuous (fun p : X × X =>
        dist p.1 p.2))) using 1
    ext p
    simp only [mem_inter_iff, mem_prod, mem_ofPred_eq, and_assoc]
  · intro p hp heq
    exact (not_le_of_gt ha) (by simpa [heq] using hp.2.2)

end PositiveQMetric.S13

#print axioms PositiveQMetric.S13.compactSeparated_pos
#print axioms PositiveQMetric.S13.compactSetDist_pos
#print axioms PositiveQMetric.S13.compactSeparation_pos
