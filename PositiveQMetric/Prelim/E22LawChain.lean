import PositiveQMetric.Prelim.E22Chain

/-! # Chaining copies with a common marginal law

An internal step of Lemma 2.7: copies may be arbitrarily dependent.
Positive weights include similarity ratios and coarse-field comparison factors.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace PositiveQMetric

/-- Marginal reference quantiles control a finite weighted chain. The
exceptional event can include all coarse-field and cutoff errors. -/
theorem e22_quantile_le_of_law_chain
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {D Y : Ω → ℝ} (hD : AEMeasurable D P) (_hY : AEMeasurable Y P)
    (copy : ι → Ω → ℝ) (hcopy : ∀ i, AEMeasurable (copy i) P)
    (hlaw : ∀ i, P.map (copy i) = P.map Y)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (bad : Set Ω)
    (hchain : ∀ ω ∉ bad, D ω ≤ ∑ i, w i * copy i ω)
    {p r : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p < 1) (hr0 : 0 < r) (hr1 : r < 1)
    (hbudget : P bad + (Fintype.card ι : ℝ≥0∞) * (1 - r) ≤ 1 - p) :
    LQGMetric.lowerQuantile (P.map D) p ≤
      (∑ i, w i) * LQGMetric.lowerQuantile (P.map Y) r := by
  classical
  have htail : (P.map Y) (Ioi (LQGMetric.lowerQuantile (P.map Y) r)) ≤ 1 - r := by
    rw [LQGMetric.measure_Ioi_eq_one_sub]
    exact tsub_le_tsub_left
      ((LQGMetric.le_measure_Iic_iff_lowerQuantile_le hr0 hr1).mpr le_rfl) 1
  have hpiece (i : ι) :
      P {ω | w i * LQGMetric.lowerQuantile (P.map Y) r < w i * copy i ω} ≤ 1 - r := by
    have hevent : {ω | w i * LQGMetric.lowerQuantile (P.map Y) r < w i * copy i ω} =
        {ω | LQGMetric.lowerQuantile (P.map Y) r < copy i ω} := by
      ext ω
      exact mul_lt_mul_iff_right₀ (hw i)
    rw [hevent]
    change P ((copy i) ⁻¹' Ioi (LQGMetric.lowerQuantile (P.map Y) r)) ≤ 1 - r
    rw [← Measure.map_apply_of_aemeasurable (hcopy i) measurableSet_Ioi, hlaw i]
    exact htail
  have hsum : (∑ i, P {ω |
      w i * LQGMetric.lowerQuantile (P.map Y) r < w i * copy i ω}) ≤
      (Fintype.card ι : ℝ≥0∞) * (1 - r) := by
    calc
      _ ≤ ∑ _i : ι, (1 - r) := Finset.sum_le_sum fun i _ => hpiece i
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h := e22_quantile_le_of_chain hD (fun i ω => w i * copy i ω)
    (fun i => w i * LQGMetric.lowerQuantile (P.map Y) r) bad hchain hp0 hp1
    ((add_le_add le_rfl hsum).trans hbudget)
  simpa only [Finset.sum_mul] using h

end PositiveQMetric

#print axioms PositiveQMetric.e22_quantile_le_of_law_chain
