import LQGMetric.Gaussian.SupTailField
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-!
# E-24: correlated Gaussian coarse blocks

The covariance row bound is an analytic input. In the source it follows from
the white-noise kernel estimate and geometric separation. This file proves
the concentration step from that bound without any independence assumption
on the coarse fields.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Classical Set TopologicalSpace

namespace PositiveQMetric

private theorem e24_gaussian_sum {Ω ι T : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {X : ι × T → Ω → ℝ} (hX : IsGaussianProcess X P) :
    IsGaussianProcess (fun (p : ι → T) ω => ∑ i, X (i, p i) ω) P := by
  classical
  apply hX.of_isGaussianProcess
  intro p
  let I : Finset (ι × T) := Finset.univ.image (fun i => (i, p i))
  let L : (I → ℝ) →L[ℝ] ℝ :=
    { toFun := fun f => ∑ i, f ⟨(i, p i), Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩
      map_add' := by intros; simp [Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum] }
  exact ⟨I, L, fun _ => rfl⟩

private theorem e24_sup_sum {ι T : Type*} [Fintype ι] [TopologicalSpace T]
    [CompactSpace T] [Nonempty T] (f : ι → T → ℝ) (hf : ∀ i, Continuous (f i)) :
    (⨆ p : ι → T, ∑ i, f i (p i)) = ∑ i, ⨆ t, f i t := by
  classical
  have hb i : BddAbove (range (f i)) := (isCompact_range (hf i)).bddAbove
  have hc : Continuous (fun p : ι → T => ∑ i, f i (p i)) :=
    continuous_finsetSum _ fun i _ => (hf i).comp (continuous_apply i)
  have hbp := (isCompact_range hc).bddAbove
  apply le_antisymm
  · apply ciSup_le
    intro p
    exact Finset.sum_le_sum fun i _ => le_ciSup (hb i) (p i)
  · have hm i : ∃ t : T, ∀ u, f i u ≤ f i t := by
      obtain ⟨t, -, ht⟩ := isCompact_univ.exists_isMaxOn
        (Set.univ_nonempty : (Set.univ : Set T).Nonempty) (hf i).continuousOn
      exact ⟨t, fun u => ht (Set.mem_univ u)⟩
    choose p hp using hm
    have he i : (⨆ t, f i t) = f i (p i) :=
      le_antisymm (ciSup_le (hp i)) (le_ciSup (hb i) _)
    simp_rw [he]
    exact le_ciSup hbp p

/-- A joint Gaussian family of coarse increments has a concentrated sum of
buffer suprema when its covariance row sums are uniformly bounded. The index
`T` may include both signs, so each supremum can be an absolute oscillation.
Neither independence between coarse blocks nor independence from fine labels
is required. -/
theorem e24_coarse_sum_tail {Ω ι T : Type*} [MeasurableSpace Ω] [Fintype ι]
    [TopologicalSpace T] [CompactSpace T] [SeparableSpace T] [Nonempty T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ι × T → Ω → ℝ)
    (hX : IsGaussianProcess X P) (h0 : ∀ i t, ∫ ω, X (i, t) ω ∂P = 0)
    (hc : ∀ i ω, Continuous (fun t => X (i, t) ω))
    (hI : ∀ i, Integrable (fun ω => ⨆ t, X (i, t) ω) P)
    {C V : ℝ} (hV : 0 ≤ V)
    (hmean : ∀ i, ∫ ω, (⨆ t, X (i, t) ω) ∂P ≤ C)
    (K : ι → ι → ℝ)
    (hcov : ∀ i j t u, cov[X (i, t), X (j, u); P] ≤ K i j)
    (hrow : ∀ i, ∑ j, K i j ≤ V) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | C * Fintype.card ι + u ≤ ∑ i, ⨆ t, X (i, t) ω} ≤
      Real.exp (-u ^ 2 / (2 * (V * Fintype.card ι))) := by
  let Z : (ι → T) → Ω → ℝ := fun p ω => ∑ i, X (i, p i) ω
  have hg : IsGaussianProcess Z P := e24_gaussian_sum hX
  have hZc : ∀ ω, Continuous (fun p => Z p ω) := fun ω =>
    continuous_finsetSum _ fun i _ => (hc i ω).comp (continuous_apply i)
  have he : ∀ ω, (⨆ p, Z p ω) = ∑ i, ⨆ t, X (i, t) ω := fun ω =>
    e24_sup_sum (fun i t => X (i, t) ω) (fun i => hc i ω)
  have hZI : Integrable (fun ω => ⨆ p, Z p ω) P := by
    simp_rw [he]
    exact integrable_finsetSum _ (fun i _ => hI i)
  have hZm : ∫ ω, (⨆ p, Z p ω) ∂P ≤ C * Fintype.card ι := by
    simp_rw [he]
    rw [integral_finsetSum _ (fun i _ => hI i)]
    calc
      ∑ i, ∫ ω, (⨆ t, X (i, t) ω) ∂P ≤ ∑ _i : ι, C :=
        Finset.sum_le_sum fun i _ => hmean i
      _ = C * Fintype.card ι := by simp [nsmul_eq_mul, mul_comm]
  have hZ0 : ∀ p, ∫ ω, Z p ω ∂P = 0 := by
    intro p
    rw [show Z p = fun ω => ∑ i, X (i, p i) ω from rfl,
      integral_finsetSum _ (fun i _ => (hX.hasGaussianLaw_eval (i, p i)).integrable)]
    simp [h0]
  have hvar : ∀ p, Var[Z p; P] ≤ Real.sqrt (V * Fintype.card ι) ^ 2 := by
    intro p
    rw [Real.sq_sqrt (by positivity), show Z p = fun ω => ∑ i, X (i, p i) ω from rfl,
      variance_fun_sum (fun i => (hX.hasGaussianLaw_eval (i, p i)).memLp_two)]
    calc
      ∑ i, ∑ j, cov[X (i, p i), X (j, p j); P] ≤ ∑ i, ∑ j, K i j :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcov i j _ _
      _ ≤ ∑ _i : ι, V := Finset.sum_le_sum fun i _ => hrow i
      _ = V * Fintype.card ι := by simp [nsmul_eq_mul, mul_comm]
  have ht := LQGMetric.SupTail.tail_iSup_le hg hZ0 hZc hZI hZm hvar hu
  simp only [Real.sq_sqrt (show 0 ≤ V * Fintype.card ι by positivity)] at ht
  simpa only [he] using ht

#print axioms e24_coarse_sum_tail

/-- The deterministic threshold `4(C + √(2V(B+1)))` makes a quarter of the
coarse oscillations failing exponentially unlikely, with exponent B per label.
The threshold is independent of the number of labels. -/
theorem e24_coarse_failure_tail {Ω ι T : Type*} [MeasurableSpace Ω] [Fintype ι]
    [TopologicalSpace T] [CompactSpace T] [SeparableSpace T] [Nonempty T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ι × T → Ω → ℝ)
    (hX : IsGaussianProcess X P) (h0 : ∀ i t, ∫ ω, X (i, t) ω ∂P = 0)
    (hc : ∀ i ω, Continuous (fun t => X (i, t) ω))
    (hI : ∀ i, Integrable (fun ω => ⨆ t, X (i, t) ω) P)
    (hnonneg : ∀ i ω, 0 ≤ ⨆ t, X (i, t) ω)
    {C V B : ℝ} (hC : 0 ≤ C) (hV : 0 < V) (hB : 0 ≤ B)
    (hmean : ∀ i, ∫ ω, (⨆ t, X (i, t) ω) ∂P ≤ C)
    (K : ι → ι → ℝ)
    (hcov : ∀ i j t u, cov[X (i, t), X (j, u); P] ≤ K i j)
    (hrow : ∀ i, ∑ j, K i j ≤ V) :
    P.real {ω | (Fintype.card ι : ℝ) / 4 ≤
      ((Finset.univ.filter (fun i =>
        4 * (C + Real.sqrt (2 * V * (B + 1))) < ⨆ t, X (i, t) ω)).card : ℝ)} ≤
      Real.exp (-B * Fintype.card ι) := by
  classical
  by_cases hn : Fintype.card ι = 0
  · simp only [hn, Nat.cast_zero, mul_zero, Real.exp_zero]
    exact measureReal_le_one
  have hn0 : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  let d := Real.sqrt (2 * V * (B + 1))
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d ^ 2 = 2 * V * (B + 1) := Real.sq_sqrt (by positivity)
  have hthreshold : 0 ≤ 4 * (C + d) := by positivity
  have hsub : {ω | (Fintype.card ι : ℝ) / 4 ≤
      ((Finset.univ.filter (fun i => 4 * (C + d) < ⨆ t, X (i, t) ω)).card : ℝ)} ⊆
      {ω | C * Fintype.card ι + d * Fintype.card ι ≤ ∑ i, ⨆ t, X (i, t) ω} := by
    intro ω hω
    let s := Finset.univ.filter (fun i => 4 * (C + d) < ⨆ t, X (i, t) ω)
    have hs : 4 * (C + d) * (s.card : ℝ) ≤ ∑ i, ⨆ t, X (i, t) ω := by
      calc
        4 * (C + d) * (s.card : ℝ) = ∑ _i ∈ s, 4 * (C + d) := by
          simp [nsmul_eq_mul, mul_comm]
        _ ≤ ∑ i ∈ s, ⨆ t, X (i, t) ω :=
          Finset.sum_le_sum fun i hi => (Finset.mem_filter.1 hi).2.le
        _ ≤ ∑ i, ⨆ t, X (i, t) ω :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun i _ _ => hnonneg i ω)
    have hmul := mul_le_mul_of_nonneg_left hω hthreshold
    change C * Fintype.card ι + d * Fintype.card ι ≤ _
    change 4 * (C + d) * (s.card : ℝ) ≤ _ at hs
    nlinarith
  have ht := e24_coarse_sum_tail P X hX h0 hc hI hV.le hmean K hcov hrow
    (u := d * Fintype.card ι) (by positivity)
  have he : -(d * Fintype.card ι) ^ 2 / (2 * (V * Fintype.card ι)) =
      -(B + 1) * Fintype.card ι := by
    rw [mul_pow, hd2]
    field_simp
  rw [he] at ht
  calc
    P.real _ ≤ P.real {ω | C * Fintype.card ι + d * Fintype.card ι ≤
        ∑ i, ⨆ t, X (i, t) ω} := measureReal_mono hsub (measure_ne_top P _)
    _ ≤ Real.exp (-(B + 1) * Fintype.card ι) := ht
    _ ≤ Real.exp (-B * Fintype.card ι) := Real.exp_le_exp.2 (by nlinarith)

#print axioms e24_coarse_failure_tail

end PositiveQMetric
