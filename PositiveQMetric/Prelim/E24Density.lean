import PositiveQMetric.Prelim.E24Fine
import PositiveQMetric.Prelim.E24Coarse

/-!
# E-24: finite annular density from independent fine labels

This is the abstract finite-label core of Lemma 2.9. The field-specific
kernel/continuity/mean estimates and conditional-kernel independence must be
supplied at its application, as recorded in the packet report.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Classical Set TopologicalSpace

namespace PositiveQMetric

private theorem e24_failure_split {Ω ι : Type*} [Fintype ι]
    (bad full : ι → Set Ω) (f : ι → Ω → ℝ) (M : ℝ)
    (htransfer : ∀ i ω, ω ∉ bad i → f i ω ≤ M → ω ∈ full i) :
    {ω | ((Finset.univ.filter (fun i => ω ∈ full i)).card : ℝ) <
      (Fintype.card ι : ℝ) / 2} ⊆
      {ω | (Fintype.card ι : ℝ) / 4 ≤
        ((Finset.univ.filter (fun i => ω ∈ bad i)).card : ℝ)} ∪
      {ω | (Fintype.card ι : ℝ) / 4 ≤
        ((Finset.univ.filter (fun i => M < f i ω)).card : ℝ)} := by
  classical
  intro ω hω
  have hsub : Finset.univ.filter (fun i => ω ∉ full i) ⊆
      (Finset.univ.filter (fun i => ω ∈ bad i)) ∪
        (Finset.univ.filter (fun i => M < f i ω)) := by
    intro i hi
    have hi' := (Finset.mem_filter.1 hi).2
    by_cases hb : ω ∈ bad i
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩)
    · have hf : M < f i ω := lt_of_not_ge fun hm => hi' (htransfer i ω hb hm)
      exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hf⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i => ω ∈ full i)
  simp only [Finset.card_univ] at hsum
  have hr : (((Finset.univ.filter (fun i => ω ∉ full i)).card : ℝ)) ≤
      ((Finset.univ.filter (fun i => ω ∈ bad i)).card : ℝ) +
        ((Finset.univ.filter (fun i => M < f i ω)).card : ℝ) := by exact_mod_cast hcard
  have hs : ((Finset.univ.filter (fun i => ω ∈ full i)).card : ℝ) +
      ((Finset.univ.filter (fun i => ω ∉ full i)).card : ℝ) = Fintype.card ι := by
    exact_mod_cast hsum
  simp only [mem_union, mem_ofPred_eq]
  by_contra hn
  push Not at hn
  change ((Finset.univ.filter (fun i => ω ∈ full i)).card : ℝ) < _ at hω
  linarith

/-- The finite-label conclusion of Lemma 2.9, for a jointly Gaussian coarse
field with explicit covariance and one-block mean bounds. Fine labels can use
additional randomness provided their *joint* independence is established.
The transfer hypothesis is precisely source assumption 2. -/
theorem e24_annular_density {Ω ι T : Type*} [MeasurableSpace Ω] [Fintype ι]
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
    (hrow : ∀ i, ∑ j, K i j ≤ V)
    (bad full : ι → Set Ω) (hind : iIndepSet bad P)
    (hp : ∀ i, P.real (bad i) ≤ Real.exp (-4 * (B + 1)))
    (htransfer : ∀ i ω, ω ∉ bad i →
      (⨆ t, X (i, t) ω) ≤ 4 * (C + Real.sqrt (2 * V * (B + 1))) → ω ∈ full i) :
    P.real {ω | ((Finset.univ.filter (fun i => ω ∈ full i)).card : ℝ) <
      (Fintype.card ι : ℝ) / 2} ≤ 2 * Real.exp (-B * Fintype.card ι) := by
  have hsplit := e24_failure_split bad full (fun i ω => ⨆ t, X (i, t) ω)
    (4 * (C + Real.sqrt (2 * V * (B + 1)))) htransfer
  have hf := e24_fine_failure_tail P bad hind hB hp
  have hg := e24_coarse_failure_tail P X hX h0 hc hI hnonneg hC hV hB hmean K hcov hrow
  exact (measureReal_mono hsplit (measure_ne_top P _)).trans
    ((measureReal_union_le _ _).trans (by linarith))

#print axioms e24_annular_density

/-- Uniform parameter selection, the quantifier order in the first assertion
of Lemma 2.9. A configuration `s` can encode any admissible collection of
locations, scales, and cutoffs. One fine parameter θ and one coarse threshold
M work for every configuration, including all finite label counts. All field
inputs are explicit; no Q or metric-measurability hypothesis occurs. -/
theorem e24_uniform_annular_density {Ω S Θ T : Type*} [MeasurableSpace Ω]
    (ι : S → Type*) [∀ s, Fintype (ι s)]
    [TopologicalSpace T] [CompactSpace T] [SeparableSpace T] [Nonempty T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ∀ s, ι s × T → Ω → ℝ)
    (hX : ∀ s, IsGaussianProcess (X s) P)
    (h0 : ∀ s i t, ∫ ω, X s (i, t) ω ∂P = 0)
    (hc : ∀ s i ω, Continuous (fun t => X s (i, t) ω))
    (hI : ∀ s i, Integrable (fun ω => ⨆ t, X s (i, t) ω) P)
    (hnonneg : ∀ s i ω, 0 ≤ ⨆ t, X s (i, t) ω)
    {C V : ℝ} (hC : 0 ≤ C) (hV : 0 < V)
    (hmean : ∀ s i, ∫ ω, (⨆ t, X s (i, t) ω) ∂P ≤ C)
    (K : ∀ s, ι s → ι s → ℝ)
    (hcov : ∀ s i j t u, cov[X s (i, t), X s (j, u); P] ≤ K s i j)
    (hrow : ∀ s i, ∑ j, K s i j ≤ V)
    (bad : Θ → ∀ s, ι s → Set Ω) (full : Θ → ℝ → ∀ s, ι s → Set Ω)
    (hind : ∀ θ s, iIndepSet (bad θ s) P)
    (hquant : ∀ p : ℝ, 0 < p → ∃ θ, ∀ s i, P.real (bad θ s i) ≤ p)
    (htransfer : ∀ θ M s i ω, ω ∉ bad θ s i →
      (⨆ t, X s (i, t) ω) ≤ M → ω ∈ full θ M s i)
    (B : ℝ) :
    ∃ θ M, 0 < M ∧ ∀ s,
      P.real {ω | ((Finset.univ.filter (fun i => ω ∈ full θ M s i)).card : ℝ) <
        (Fintype.card (ι s) : ℝ) / 2} ≤ 2 * Real.exp (-B * Fintype.card (ι s)) := by
  let R := max B 0
  have hR : 0 ≤ R := le_max_right _ _
  obtain ⟨θ, hθ⟩ := hquant (Real.exp (-4 * (R + 1))) (Real.exp_pos _)
  let M := 4 * (C + Real.sqrt (2 * V * (R + 1)))
  have hM : 0 < M := by
    have hs : 0 < Real.sqrt (2 * V * (R + 1)) := Real.sqrt_pos.2 (by positivity)
    dsimp [M]
    linarith
  refine ⟨θ, M, hM, fun s => ?_⟩
  have ht := e24_annular_density P (X s) (hX s) (h0 s) (hc s) (hI s)
    (hnonneg s) hC hV hR (hmean s) (K s) (hcov s) (hrow s)
    (bad θ s) (full θ M s) (hind θ s) (hθ s) (htransfer θ M s)
  refine ht.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num))
  simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_right
    (le_max_left B 0) (Nat.cast_nonneg (Fintype.card (ι s))))

#print axioms e24_uniform_annular_density

end PositiveQMetric
