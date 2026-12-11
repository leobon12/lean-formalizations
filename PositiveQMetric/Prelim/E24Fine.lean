import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-!
# E-24: independent fine labels

The subset-union step of Lemma 2.9 (paper pp. 12–13). This probability lemma
does not assume anything about a metric, the dimension, or Q.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Classical

namespace PositiveQMetric

private theorem e24_subset_tail {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (bad : ι → Set Ω)
    {B : ℝ} (hB : 0 ≤ B)
    (hsub : ∀ s : Finset ι,
      P.real (⋂ i ∈ s, bad i) ≤ Real.exp (-4 * (B + 1) * s.card)) :
    P.real {ω | (Fintype.card ι : ℝ) / 4 ≤
      ((Finset.univ.filter (fun i => ω ∈ bad i)).card : ℝ)} ≤
      Real.exp (-B * Fintype.card ι) := by
  classical
  let choices := (Finset.univ : Finset ι).powerset.filter
    (fun s => (Fintype.card ι : ℝ) / 4 ≤ (s.card : ℝ))
  have hcover : {ω | (Fintype.card ι : ℝ) / 4 ≤
      ((Finset.univ.filter (fun i => ω ∈ bad i)).card : ℝ)} ⊆
      ⋃ s ∈ choices, ⋂ i ∈ s, bad i := by
    intro ω hω
    refine Set.mem_iUnion.2 ⟨Finset.univ.filter (fun i => ω ∈ bad i),
      Set.mem_iUnion.2 ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), hω⟩
    · simp only [Set.mem_iInter]
      exact fun i hi => (Finset.mem_filter.1 hi).2
  have hterm (s : Finset ι) (hs : s ∈ choices) :
      P.real (⋂ i ∈ s, bad i) ≤ Real.exp (-(B + 1) * Fintype.card ι) := by
    refine (hsub s).trans (Real.exp_le_exp.2 ?_)
    have hc := (Finset.mem_filter.1 hs).2
    nlinarith
  have hc : choices.card ≤ 2 ^ Fintype.card ι := by
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
      (by rw [Finset.card_powerset, Finset.card_univ])
  have hpow : (2 : ℝ) ^ Fintype.card ι ≤ Real.exp (Fintype.card ι : ℝ) := by
    calc
      (2 : ℝ) ^ Fintype.card ι ≤ (Real.exp 1) ^ Fintype.card ι := by
        gcongr
        linarith [Real.add_one_le_exp (1 : ℝ)]
      _ = Real.exp (Fintype.card ι : ℝ) := by rw [← Real.exp_nat_mul]; simp
  calc
    P.real _ ≤ P.real (⋃ s ∈ choices, ⋂ i ∈ s, bad i) :=
      measureReal_mono hcover (measure_ne_top P _)
    _ ≤ ∑ s ∈ choices, P.real (⋂ i ∈ s, bad i) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _s ∈ choices, Real.exp (-(B + 1) * Fintype.card ι) :=
      Finset.sum_le_sum hterm
    _ = (choices.card : ℝ) * Real.exp (-(B + 1) * Fintype.card ι) := by
      simp [nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ Fintype.card ι * Real.exp (-(B + 1) * Fintype.card ι) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Real.exp_nonneg _)
    _ ≤ Real.exp (Fintype.card ι : ℝ) *
        Real.exp (-(B + 1) * Fintype.card ι) :=
      mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
    _ = Real.exp (-B * Fintype.card ι) := by rw [← Real.exp_add]; congr 1; ring

/-- The fine-label part of Lemma 2.9. The real-valued quarter threshold covers
all finite cardinalities without integer-rounding conventions. -/
theorem e24_fine_failure_tail {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (bad : ι → Set Ω)
    (hind : iIndepSet bad P) {B : ℝ} (hB : 0 ≤ B)
    (hp : ∀ i, P.real (bad i) ≤ Real.exp (-4 * (B + 1))) :
    P.real {ω | (Fintype.card ι : ℝ) / 4 ≤
      ((Finset.univ.filter (fun i => ω ∈ bad i)).card : ℝ)} ≤
      Real.exp (-B * Fintype.card ι) := by
  classical
  apply e24_subset_tail P bad hB
  intro s
  rw [Measure.real, hind.meas_biInter s, ENNReal.toReal_prod]
  calc
    ∏ i ∈ s, (P (bad i)).toReal ≤ ∏ _i ∈ s, Real.exp (-4 * (B + 1)) :=
      Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) (fun i _ => hp i)
    _ = Real.exp (-4 * (B + 1) * s.card) := by
      rw [Finset.prod_const, ← Real.exp_nat_mul]; congr 1; ring

#print axioms e24_fine_failure_tail

end PositiveQMetric
