import LQGMetric.Prob.Quantile

/-! # Finite-chain quantile bound

The union-bound step in the proof of Lemma 2.7. Dependence between pieces
is arbitrary. The exceptional set can include coarse-field and cutoff errors.
This is an internal probability lemma, not the geometric assertion (2.16).
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace PositiveQMetric

/-- A chain dominated outside an exceptional set has a quantile bounded
by the sum of piece thresholds, provided their total failure budget is
at most `1-p`. No independence or atomlessness is required. -/
theorem e22_quantile_le_of_chain
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Ω → ℝ} (hD : AEMeasurable D P)
    (piece : ι → Ω → ℝ) (threshold : ι → ℝ) (bad : Set Ω)
    (hchain : ∀ ω ∉ bad, D ω ≤ ∑ i, piece i ω)
    {p : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p < 1)
    (hbudget : P bad + ∑ i, P {ω | threshold i < piece i ω} ≤ 1 - p) :
    LQGMetric.lowerQuantile (P.map D) p ≤ ∑ i, threshold i := by
  classical
  have hsub : {ω | (∑ i, threshold i) < D ω} ⊆
      bad ∪ ⋃ i, {ω | threshold i < piece i ω} := by
    intro ω hω
    by_cases hb : ω ∈ bad
    · exact Or.inl hb
    · right
      by_contra hnone
      have hle : ∀ i, piece i ω ≤ threshold i := by
        intro i
        exact not_lt.mp fun hi => hnone (mem_iUnion.mpr ⟨i, hi⟩)
      exact (not_le.mpr hω) ((hchain ω hb).trans (Finset.sum_le_sum fun i _ => hle i))
  have htail : (P.map D) (Ioi (∑ i, threshold i)) ≤ 1 - p := by
    rw [Measure.map_apply_of_aemeasurable hD measurableSet_Ioi]
    exact (measure_mono hsub).trans
      ((measure_union_le _ _).trans
        ((add_le_add le_rfl (measure_iUnion_fintype_le P _)).trans hbudget))
  apply (LQGMetric.le_measure_Iic_iff_lowerQuantile_le hp0 hp1).mp
  have hsum : (P.map D) (Iic (∑ i, threshold i)) +
      (P.map D) (Ioi (∑ i, threshold i)) = 1 := by
    rw [← compl_Iic, measure_add_measure_compl measurableSet_Iic, measure_univ]
  apply ENNReal.le_of_add_le_add_right (a := 1 - p) (by finiteness)
  calc
    p + (1 - p) = 1 := add_tsub_cancel_of_le hp1.le
    _ = (P.map D) (Iic (∑ i, threshold i)) +
        (P.map D) (Ioi (∑ i, threshold i)) := hsum.symm
    _ ≤ (P.map D) (Iic (∑ i, threshold i)) + (1 - p) := add_le_add le_rfl htail

end PositiveQMetric

#print axioms PositiveQMetric.e22_quantile_le_of_chain
