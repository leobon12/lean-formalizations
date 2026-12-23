import NonposCharge.Defs.S02
import Mathlib.Dynamics.Ergodic.Conservative

/-!
# Lemma 2.26 (`lem:maximal`): two facts from ergodic theory
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set

namespace NonposCharge.Proofs

namespace ErgFacts

/-- The covering argument on the integers: if every `j` with `s j` starts an interval of length `n ≤ N` on which the sum of `f ≥ 0` is more than `l n`, then
`l` times the number of these `j` in `[j₀,M)` is at most the sum of `f` over `[j₀,M+N)`. -/
theorem covering_sum {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) {s : ℕ → Prop} [DecidablePred s] {l : ℝ} (hl : 0 < l) {N : ℕ}
    (h : ∀ j, s j → ∃ n ≤ N, l * n < ∑ i ∈ Finset.range n, f (j + i)) (M : ℕ) :
    ∀ r j₀ : ℕ, M - j₀ ≤ r → l * ∑ j ∈ Finset.Ico j₀ M, (if s j then (1 : ℝ) else 0) ≤ ∑ i ∈ Finset.Ico j₀ (M + N), f i := by
  have hpos : ∀ a b : ℕ, 0 ≤ ∑ i ∈ Finset.Ico a b, f i := fun a b => Finset.sum_nonneg fun i _ => hf i
  intro r
  induction r with
  | zero =>
    intro j₀ hj
    rw [Finset.Ico_eq_empty_of_le (by omega : M ≤ j₀)]
    simpa using hpos _ _
  | succ r ih =>
    intro j₀ hj
    rcases le_or_gt M j₀ with hM | hM
    · rw [Finset.Ico_eq_empty_of_le hM]; simpa using hpos _ _
    by_cases hs : s j₀
    · obtain ⟨n, hnN, hn⟩ := h j₀ hs
      have hn0 : n ≠ 0 := by rintro rfl; simp at hn
      have h1 := ih (j₀ + n) (by omega)
      have h2 : ∑ i ∈ Finset.Ico j₀ (M + N), f i = ∑ i ∈ Finset.range n, f (j₀ + i) + ∑ i ∈ Finset.Ico (j₀ + n) (M + N), f i := by
        rw [← Finset.sum_Ico_consecutive f (by omega : j₀ ≤ j₀ + n) (by omega : j₀ + n ≤ M + N), Finset.sum_Ico_eq_sum_range,
          Nat.add_sub_cancel_left]
      have h3 : ∑ j ∈ Finset.Ico j₀ M, (if s j then (1 : ℝ) else 0) ≤ n + ∑ j ∈ Finset.Ico (j₀ + n) M, (if s j then (1 : ℝ) else 0) := by
        have hsub : Finset.Ico j₀ M ⊆ Finset.Ico j₀ (j₀ + n) ∪ Finset.Ico (j₀ + n) M := fun i hi => by
          simp only [Finset.mem_union, Finset.mem_Ico] at hi ⊢; omega
        have hnn : ∀ i, (0 : ℝ) ≤ if s i then (1 : ℝ) else 0 := fun i => by split_ifs <;> norm_num
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hnn i).trans ?_
        rw [Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
        refine add_le_add ?_ le_rfl
        refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun i _ => ?_).trans (by simp)
        split_ifs <;> norm_num
      rw [h2]
      nlinarith [mul_le_mul_of_nonneg_left h3 hl.le]
    · have h1 := ih (j₀ + 1) (by omega)
      rw [Finset.sum_eq_sum_Ico_succ_bot hM, ite_eq_right hs, zero_add, Finset.sum_eq_sum_Ico_succ_bot (by omega : j₀ < M + N)]
      linarith [hf j₀]

variable {X : Type*} [MeasurableSpace X]

omit [MeasurableSpace X] in
theorem ncard_eq_sum (θ : X → X) (B : Set X) (n : ℕ) (ω : X) :
    ((({i | i < n ∧ θ^[i] ω ∈ B} : Set ℕ).ncard : ℕ) : ℝ) = ∑ i ∈ Finset.range n, B.indicator (fun _ => (1 : ℝ)) (θ^[i] ω) := by
  classical
  have : ({i | i < n ∧ θ^[i] ω ∈ B} : Set ℕ) = ((Finset.range n).filter fun i => θ^[i] ω ∈ B : Finset ℕ) := by ext i; simp
  rw [this, Set.ncard_coe_finset, Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by simp [indicator_apply]

/-- The maximal inequality for `n ≤ N`. -/
theorem maximal_le (Q : Measure X) [IsProbabilityMeasure Q] {θ : X → X} (hθ : MeasurePreserving θ Q Q) {B : Set X} (hB : MeasurableSet B)
    {l : ℝ} (hl : 0 < l) (N : ℕ) :
    l * Q.real {ω | ∃ n ≤ N, l * n < ∑ i ∈ Finset.range n, B.indicator (fun _ => (1 : ℝ)) (θ^[i] ω)} ≤ Q.real B := by
  classical
  set S : Set X := {ω | ∃ n ≤ N, l * n < ∑ i ∈ Finset.range n, B.indicator (fun _ => (1 : ℝ)) (θ^[i] ω)} with hSdef
  have hind : ∀ {A : Set X}, MeasurableSet A → ∀ i, Measurable fun ω => A.indicator (fun _ => (1 : ℝ)) (θ^[i] ω) := fun hA i =>
    (measurable_const.indicator hA).comp (hθ.iterate i).measurable
  have hS : MeasurableSet S := by
    have : S = ⋃ n ∈ Finset.range (N + 1), {ω | l * n < ∑ i ∈ Finset.range n, B.indicator (fun _ => (1 : ℝ)) (θ^[i] ω)} := by
      ext ω; simp [hSdef]
    rw [this]
    exact Finset.measurableSet_biUnion _ fun n _ => measurableSet_lt measurable_const (Finset.measurable_sum _ fun i _ => hind hB i)
  have hint : ∀ {A : Set X}, MeasurableSet A → ∀ i, Integrable (fun ω => A.indicator (fun _ => (1 : ℝ)) (θ^[i] ω)) Q := fun {A} hA i => by
    refine Integrable.of_bound (hind hA i).aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)
    by_cases h : θ^[i] ω ∈ A <;> simp [h]
  have hval : ∀ {A : Set X}, MeasurableSet A → ∀ i, ∫ ω, A.indicator (fun _ => (1 : ℝ)) (θ^[i] ω) ∂Q = Q.real A := fun {A} hA i => by
    have h1 : (fun ω => A.indicator (fun _ => (1 : ℝ)) (θ^[i] ω)) = (θ^[i] ⁻¹' A).indicator fun _ => (1 : ℝ) := rfl
    rw [h1, integral_indicator_const _ ((hθ.iterate i).measurable hA), smul_eq_mul, mul_one, measureReal_def, measureReal_def,
      (hθ.iterate i).measure_preimage hA.nullMeasurableSet]
  have key : ∀ M : ℕ, l * (M * Q.real S) ≤ ((M + N : ℕ) : ℝ) * Q.real B := fun M => by
    have hpt : ∀ ω, l * ∑ j ∈ Finset.range M, S.indicator (fun _ => (1 : ℝ)) (θ^[j] ω) ≤
        ∑ i ∈ Finset.range (M + N), B.indicator (fun _ => (1 : ℝ)) (θ^[i] ω) := fun ω => by
      have := covering_sum (f := fun i => B.indicator (fun _ => (1 : ℝ)) (θ^[i] ω)) (fun i => indicator_nonneg (fun _ _ => zero_le_one) _)
        (s := fun j => θ^[j] ω ∈ S) hl (N := N) (fun j hj => ?_) M M 0 (by omega)
      · simpa only [Finset.range_eq_Ico, indicator_apply] using this
      · obtain ⟨n, hn, h⟩ := hj
        refine ⟨n, hn, h.trans_eq (Finset.sum_congr rfl fun i _ => ?_)⟩
        rw [add_comm j i, Function.iterate_add_apply]
    have := integral_mono ((integrable_finsetSum _ fun j _ => hint hS j).const_mul l) (integrable_finsetSum _ fun i _ => hint hB i) hpt
    rw [integral_const_mul, integral_finsetSum _ fun j _ => hint hS j, integral_finsetSum _ fun i _ => hint hB i] at this
    simpa only [hval hS, hval hB, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using this
  by_contra! hcon
  obtain ⟨M, hM⟩ := exists_nat_gt (N * Q.real B / (l * Q.real S - Q.real B))
  rw [div_lt_iff₀ (sub_pos.2 hcon)] at hM
  have := key M
  push_cast at this
  nlinarith

end ErgFacts

open ErgFacts

/-- **Lemma 2.26** (`lem:maximal`). -/
theorem two_ergodic_facts {X : Type*} [MeasurableSpace X] (Q : Measure X) [IsProbabilityMeasure Q] {θ : X → X}
    (hθ : MeasurePreserving θ Q Q) {B : Set X} (hB : MeasurableSet B) :
    (∀ l : ℝ, 0 < l → Q {ω | ∃ n : ℕ, l * n < ({i | i < n ∧ θ^[i] ω ∈ B} : Set ℕ).ncard} ≤ ENNReal.ofReal l⁻¹ * Q B) ∧
    ∀ᵐ ω ∂Q, ω ∈ B → ∃ᶠ j : ℕ in atTop, θ^[j] ω ∈ B := by
  refine ⟨fun l hl => ?_, hθ.conservative.ae_mem_imp_frequently_image_mem hB.nullMeasurableSet⟩
  simp only [ncard_eq_sum]
  have hU : {ω | ∃ n : ℕ, l * n < ∑ i ∈ Finset.range n, B.indicator (fun _ => (1 : ℝ)) (θ^[i] ω)} =
      ⋃ N : ℕ, {ω | ∃ n ≤ N, l * n < ∑ i ∈ Finset.range n, B.indicator (fun _ => (1 : ℝ)) (θ^[i] ω)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨n, hn⟩ => ⟨n, n, le_rfl, hn⟩, fun ⟨_, n, _, hn⟩ => ⟨n, hn⟩⟩
  have hmono : Monotone fun N : ℕ => {ω | ∃ n ≤ N, l * n < ∑ i ∈ Finset.range n, B.indicator (fun _ => (1 : ℝ)) (θ^[i] ω)} :=
    fun N N' h ω ⟨n, hn, hω⟩ => ⟨n, hn.trans h, hω⟩
  rw [hU, hmono.measure_iUnion]
  refine iSup_le fun N => ?_
  have h := maximal_le Q hθ hB hl N
  rw [← ofReal_measureReal (μ := Q) (s := B), ← ENNReal.ofReal_mul (inv_nonneg.2 hl.le), ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (by positivity), inv_mul_eq_div, le_div_iff₀ hl, mul_comm]
  exact h

end NonposCharge.Proofs
