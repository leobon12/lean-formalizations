import PositiveQMetric.Appendix.A9Partitions
import Mathlib.Topology.Order.ProjIcc

/-! # Countable metric-speed tests in Lemma A.9 (paper pp. 103–104) -/

noncomputable section

open Set Filter Topology HigherDimLQGMetric
open scoped NNReal ENNReal

namespace PositiveQMetric.Appendix

/-- The metric-Lipschitz condition on the source's compact time interval. -/
def MetricSpeedBound {X : Type*} (D : X → X → ℝ≥0∞) (P : ℝ → X)
    (C : ℝ≥0) (a b : ℝ) : Prop :=
  ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, D (P s) (P t) ≤ ENNReal.ofReal (C * dist s t)

private theorem projIcc_mem_rationalTimes {a b : ℝ} (hab : a ≤ b) (q : ℚ) :
    (projIcc a b hab (q : ℝ) : ℝ) ∈ rationalTimes a b := by
  rw [coe_projIcc]
  unfold rationalTimes
  rcases le_total (q : ℝ) b with hqb | hbq
  · rw [min_eq_right hqb]
    rcases le_total (q : ℝ) a with hqa | haq
    · rw [max_eq_left hqa]; exact mem_insert _ _
    · rw [max_eq_right haq]
      exact mem_insert_of_mem _ (mem_insert_of_mem _ ⟨q, rfl⟩)
  · rw [min_eq_left hbq, max_eq_right hab]
    exact mem_insert_of_mem _ (mem_insert _ _)

/-- Lemma A.9 (pp. 103–104): metric-Lipschitz inequalities at rational times,
with the endpoints included, are equivalent to the inequalities at every time. -/
theorem metricSpeedBound_iff_rational {X : Type*} [TopologicalSpace X]
    (D : X → X → ℝ≥0∞)
    (hD : LowerSemicontinuous (fun xy : X × X => D xy.1 xy.2))
    (P : ℝ → X) (hP : Continuous P) (C : ℝ≥0) {a b : ℝ} (hab : a ≤ b) :
    MetricSpeedBound D P C a b ↔
      ∀ s t : rationalTimes a b, (s : ℝ) ∈ Icc a b → (t : ℝ) ∈ Icc a b →
        D (P s) (P t) ≤ ENNReal.ofReal (C * dist (s : ℝ) (t : ℝ)) := by
  constructor
  · intro h s t hs ht
    exact h s hs t ht
  · intro h s hs t ht
    let r : ℚ → Icc a b := projIcc a b hab ∘ ((↑) : ℚ → ℝ)
    have hr : DenseRange r :=
      (projIcc_surjective hab).denseRange.comp Rat.denseRange_cast continuous_projIcc
    have hrr := hr.prodMap hr
    let f : (Icc a b) × (Icc a b) → ℝ≥0∞ := fun st => D (P st.1) (P st.2)
    let g : (Icc a b) × (Icc a b) → ℝ≥0∞ :=
      fun st => ENNReal.ofReal (C * dist (st.1 : ℝ) (st.2 : ℝ))
    have hf : LowerSemicontinuous f := hD.comp
      ((hP.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        (hP.comp (continuous_subtype_val.comp continuous_snd)))
    have hg : Continuous g := ENNReal.continuous_ofReal.comp
      (continuous_const.mul ((continuous_subtype_val.comp continuous_fst).dist
        (continuous_subtype_val.comp continuous_snd)))
    have hc : IsClosed {st | f st ≤ g st} :=
      (lowerSemicontinuous_iff_isClosed_epigraph.mp hf).preimage (continuous_id.prodMk hg)
    have hi : range (Prod.map r r) ⊆ {st | f st ≤ g st} := by
      rintro _ ⟨⟨q, q'⟩, rfl⟩
      exact h ⟨_, projIcc_mem_rationalTimes hab q⟩
        ⟨_, projIcc_mem_rationalTimes hab q'⟩ (r q).property (r q').property
    exact (closure_minimal hi hc) (hrr (⟨s, hs⟩, ⟨t, ht⟩))

/-- Lemma A.9: metric-Lipschitz conditions are countable Borel tests jointly
in the distance, curve, and finite speed-bound coordinates. -/
theorem measurableSet_metricSpeedBound {Z X : Type*} [MeasurableSpace Z]
    [TopologicalSpace X] [MeasurableSpace X]
    (D : Z → X → X → ℝ≥0∞) (P : Z → ℝ → X) (C : Z → ℝ≥0)
    {a b : ℝ} (hab : a ≤ b)
    (hDt : ∀ z, LowerSemicontinuous (fun xy : X × X => D z xy.1 xy.2))
    (hDm : Measurable (fun zxy : Z × (X × X) => D zxy.1 zxy.2.1 zxy.2.2))
    (hPt : ∀ z, Continuous (P z)) (hPm : ∀ t, Measurable (fun z => P z t))
    (hC : Measurable C) :
    MeasurableSet {z | MetricSpeedBound (D z) (P z) (C z) a b} := by
  simp_rw [metricSpeedBound_iff_rational _ (hDt _) _ (hPt _) _ hab]
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun s => MeasurableSet.iInter fun t =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le
    (hDm.comp (measurable_id.prodMk ((hPm s).prodMk (hPm t))))
    ((hC.coe_nnreal_real.mul_const (dist (s : ℝ) (t : ℝ))).ennreal_ofReal)

/-- The rational metric-speed tests used in the paper bound the full metric
length by speed times duration. -/
theorem MetricSpeedBound.curveLength_le {X : Type*} {D : X → X → ℝ≥0∞}
    {P : ℝ → X} {C : ℝ≥0} {a b : ℝ} (h : MetricSpeedBound D P C a b) :
    curveLengthWith D P a b ≤ ENNReal.ofReal (C * (b - a)) := by
  apply partitionSup_le
  intro p
  calc
    p.sum (fun s t => D (P s) (P t)) ≤
        ∑ i ∈ Finset.range p.n, ENNReal.ofReal (C * (p.t (i + 1) - p.t i)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hin := Finset.mem_range.mp hi
      have hb := h _ (p.mem_Icc hin.le) _ (p.mem_Icc hin)
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (p.step hin).2.1), neg_sub] at hb
      exact hb
    _ = ENNReal.ofReal (C * (b - a)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg]
      · rw [← Finset.mul_sum, Finset.sum_range_sub, p.zero, p.last]
      · intro i hi
        exact mul_nonneg C.property (sub_nonneg.mpr (p.step (Finset.mem_range.mp hi)).2.1)

end PositiveQMetric.Appendix
