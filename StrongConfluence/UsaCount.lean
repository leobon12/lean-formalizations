import HigherDimLFPP.Perc.Clusters
import Mathlib.Probability.Notation

/-!
# Usable sites, part 1: large ∗-connected sets of failed sites, two kinds of failure

* `exists_cover`: a `∗`-connected set with at least `m + 1` points, `x` one of them, contains the points of a `∗`-path from `x` with `2m` steps which visits exactly `m + 1` points. So there are at most `9^{dm}` such sets of points
  (`card_sChainsFrom_le`). The number of POINTS counts here, not the diameter as in `measure_peierlsEvent_le`.
* `measure_two_kinds_le`: every point of a finite set `s` fails in one of two ways, with ranges `r₁`, `r₂` and probabilities `≤ φ^{2(rᵢ+1)^d}`: probability `≤ (2φ)^{|s|}`.
* `measure_conn_le`: the probability of a `∗`-connected set of at least `m` failed points which contains `x` is `≤ (2·9^d·φ)^m`.
-/

set_option autoImplicit false
open MeasureTheory Relation HigherDimLFPP.Perc
open scoped ENNReal

namespace StrongConfluence.Usa

variable {d : ℕ}

/-- a step from a finite part of a `∗`-connected set to a new point -/
theorem exists_step {C : Set (Zd d)} (hC : ConnIn C SAdj) {s : Finset (Zd d)} {x y : Zd d} (hx : x ∈ s) (hxC : x ∈ C) (hy : y ∈ C) (hys : y ∉ s) : ∃ u ∈ s, ∃ v ∈ C, v ∉ s ∧ SAdj u v := by
  have key : ∀ z, ReflTransGen (StepIn C SAdj) x z → z ∉ s → ∃ u ∈ s, ∃ v ∈ C, v ∉ s ∧ SAdj u v := fun z hz => by
    induction hz with
    | refl => exact fun h => absurd hx h
    | @tail b c _ hbc ih =>
      intro hc
      by_cases hb : b ∈ s
      · exact ⟨b, hb, c, hbc.2.1, hc, hbc.2.2⟩
      · exact ih hb
  exact key y (hC x hxC y hy) hys

/-- a visit of `v` from `u`, put into a path -/
theorem insert_step {u v : Zd d} (huv : SAdj u v) : ∀ {l : List (Zd d)}, l.IsChain SAdj → u ∈ l → ∃ l' : List (Zd d), l'.IsChain SAdj ∧ l'.head? = l.head? ∧ l'.length = l.length + 2 ∧ ∀ y, y ∈ l' ↔ y ∈ l ∨ y = v := by
  intro l hl hu
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hu
  refine ⟨a ++ u :: v :: u :: b, ?_, by cases a <;> rfl, by simp only [List.length_append, List.length_cons]; omega, fun y => ?_⟩
  · rw [List.isChain_append] at hl ⊢
    refine ⟨hl.1, ?_, by simpa using hl.2.2⟩
    exact List.isChain_cons_cons.2 ⟨huv, List.isChain_cons_cons.2 ⟨huv.symm, hl.2.1⟩⟩
  · simp only [List.mem_append, List.mem_cons]; tauto

/-- **The covering path.** -/
theorem exists_cover {C : Set (Zd d)} (hC : ConnIn C SAdj) {x : Zd d} (hx : x ∈ C) (m : ℕ) (hm : ((m + 1 : ℕ) : ℕ∞) ≤ C.encard) :
    ∃ t : List (Zd d), (x :: t).IsChain SAdj ∧ t.length = 2 * m ∧ (∀ y ∈ x :: t, y ∈ C) ∧ (x :: t).toFinset.card = m + 1 := by
  induction m with
  | zero => exact ⟨[], by simp, rfl, by simpa using hx, by simp⟩
  | succ m ih =>
    obtain ⟨t, h1, h2, h3, h4⟩ := ih (le_trans (by exact_mod_cast Nat.le_succ _) hm)
    have h5 : ¬ C ⊆ ((x :: t).toFinset : Set (Zd d)) := fun h => by
      have h6 := hm.trans (Set.encard_le_encard h)
      rw [Set.encard_coe_eq_coe_finsetCard, h4] at h6
      have : m + 1 + 1 ≤ m + 1 := by exact_mod_cast h6
      omega
    obtain ⟨y, hy, hy'⟩ := Set.not_subset.1 h5
    obtain ⟨u, hu, v, hv, hv', huv⟩ := exists_step hC (s := (x :: t).toFinset) (x := x) (by simp) hx hy hy'
    obtain ⟨l, h6, h7, h8, h9⟩ := insert_step huv h1 (List.mem_toFinset.1 hu)
    obtain ⟨t', rfl⟩ : ∃ t', l = x :: t' := by
      cases l with
      | nil => simp at h7
      | cons a l => simp only [List.head?_cons, Option.some.injEq] at h7; exact ⟨l, by rw [h7]⟩
    refine ⟨t', h6, by simp only [List.length_cons] at h8; omega, fun y hy => ?_, ?_⟩
    · rcases (h9 y).1 hy with h | rfl
      · exact h3 y h
      · exact hv
    · have h10 : (x :: t').toFinset = insert v (x :: t).toFinset := by
        ext y; rw [List.mem_toFinset, h9, Finset.mem_insert, List.mem_toFinset, or_comm]
      rw [h10, Finset.card_insert_of_notMem hv', h4]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Two kinds of failure on a prescribed finite set.** -/
theorem measure_two_kinds_le {B₁ B₂ : Zd d → Set Ω} {r₁ r₂ : ℕ} {φ : ℝ≥0∞} (hφ : φ ≤ 1) (h₁ : ∀ x, μ (B₁ x) ≤ (φ ^ 2) ^ ((r₁ + 1) ^ d)) (h₂ : ∀ x, μ (B₂ x) ≤ (φ ^ 2) ^ ((r₂ + 1) ^ d))
    (i₁ : ProductBound μ B₁ r₁) (i₂ : ProductBound μ B₂ r₂) (s : Finset (Zd d)) : μ {ω | ∀ y ∈ s, ω ∈ B₁ y ∪ B₂ y} ≤ (2 * φ) ^ s.card := by
  classical
  have hφ2 : φ ^ 2 ≤ 1 := pow_le_one₀ bot_le hφ
  have key : ∀ T ∈ s.powerset, μ ({ω | ∀ y ∈ T.toList, ω ∈ B₁ y} ∩ {ω | ∀ y ∈ (s \ T).toList, ω ∈ B₂ y}) ≤ φ ^ s.card := fun T hT => by
    have h3 := list_bound μ B₁ r₁ hφ2 le_rfl h₁ i₁ T.toList T.nodup_toList
    have h4 := list_bound μ B₂ r₂ hφ2 le_rfl h₂ i₂ (s \ T).toList (s \ T).nodup_toList
    rw [Finset.length_toList, ← pow_mul] at h3 h4
    have h5 := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.1 hT)
    rcases le_total T.card (s \ T).card with h | h
    · exact (measure_mono Set.inter_subset_right).trans (h4.trans (pow_le_pow_right_of_le_one' hφ (by omega)))
    · exact (measure_mono Set.inter_subset_left).trans (h3.trans (pow_le_pow_right_of_le_one' hφ (by omega)))
  have hsub : {ω | ∀ y ∈ s, ω ∈ B₁ y ∪ B₂ y} ⊆ ⋃ T ∈ s.powerset, ({ω | ∀ y ∈ T.toList, ω ∈ B₁ y} ∩ {ω | ∀ y ∈ (s \ T).toList, ω ∈ B₂ y}) := fun ω hω => by
    refine Set.mem_iUnion₂.2 ⟨s.filter fun y => ω ∈ B₁ y, Finset.mem_powerset.2 (Finset.filter_subset _ _), fun y hy => ?_, fun y hy => ?_⟩
    · exact (Finset.mem_filter.1 (Finset.mem_toList.1 hy)).2
    · have h := Finset.mem_sdiff.1 (Finset.mem_toList.1 hy)
      exact (hω y h.1).resolve_left fun h' => h.2 (Finset.mem_filter.2 ⟨h.1, h'⟩)
  calc μ {ω | ∀ y ∈ s, ω ∈ B₁ y ∪ B₂ y} ≤ ∑ T ∈ s.powerset, φ ^ s.card := (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum key))
    _ = (2 * φ) ^ s.card := by rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, mul_pow]; push_cast; rfl

/-- **The counting part**: a `∗`-connected set of at least `m` failed points through `x`. -/
theorem measure_conn_le [IsProbabilityMeasure μ] {B₁ B₂ : Zd d → Set Ω} {r₁ r₂ : ℕ} {φ : ℝ≥0∞} (hφ : φ ≤ 1) (h₁ : ∀ x, μ (B₁ x) ≤ (φ ^ 2) ^ ((r₁ + 1) ^ d)) (h₂ : ∀ x, μ (B₂ x) ≤ (φ ^ 2) ^ ((r₂ + 1) ^ d))
    (i₁ : ProductBound μ B₁ r₁) (i₂ : ProductBound μ B₂ r₂) (x : Zd d) (m : ℕ) :
    μ {ω | ∃ C : Set (Zd d), x ∈ C ∧ ConnIn C SAdj ∧ (m : ℕ∞) ≤ C.encard ∧ ∀ y ∈ C, ω ∈ B₁ y ∪ B₂ y} ≤ (2 * 9 ^ d * φ) ^ m := by
  classical
  rcases m with _ | m
  · rw [pow_zero]; exact prob_le_one
  let A := (sChainsFrom x (2 * m)).filter fun l => l.toFinset.card = m + 1
  have hsub : {ω | ∃ C : Set (Zd d), x ∈ C ∧ ConnIn C SAdj ∧ ((m + 1 : ℕ) : ℕ∞) ≤ C.encard ∧ ∀ y ∈ C, ω ∈ B₁ y ∪ B₂ y} ⊆ ⋃ l ∈ A, {ω | ∀ y ∈ l.toFinset, ω ∈ B₁ y ∪ B₂ y} := by
    rintro ω ⟨C, hx, hC, hm, h⟩
    obtain ⟨t, h3, h4, h5, h6⟩ := exists_cover hC hx m hm
    exact Set.mem_iUnion₂.2 ⟨x :: t, Finset.mem_filter.2 ⟨mem_sChainsFrom _ x t h3 h4, h6⟩, fun y hy => h y (h5 y (List.mem_toFinset.1 hy))⟩
  have hA : (A.card : ℝ≥0∞) ≤ (9 ^ d) ^ (m + 1) := by
    have h3 : A.card ≤ (9 ^ d) ^ (m + 1) := calc
      A.card ≤ (3 ^ d - 1) ^ (2 * m) := (Finset.card_filter_le _ _).trans (card_sChainsFrom_le x _)
      _ ≤ (3 ^ d) ^ (2 * m) := Nat.pow_le_pow_left (Nat.sub_le _ _) _
      _ = (9 ^ d) ^ m := by rw [pow_mul, ← pow_mul 3 d 2, mul_comm d 2, pow_mul 3 2 d]; norm_num
      _ ≤ (9 ^ d) ^ (m + 1) := Nat.pow_le_pow_right (by positivity) (Nat.le_succ m)
    exact_mod_cast h3
  calc _ ≤ ∑ l ∈ A, (2 * φ) ^ (m + 1) := (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun l hl => by
        rw [← (Finset.mem_filter.1 hl).2]; exact measure_two_kinds_le hφ h₁ h₂ i₁ i₂ l.toFinset))
    _ = A.card * (2 * φ) ^ (m + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (9 ^ d) ^ (m + 1) * (2 * φ) ^ (m + 1) := mul_le_mul_left hA _
    _ = (2 * 9 ^ d * φ) ^ (m + 1) := by rw [← mul_pow]; congr 1; ring

end StrongConfluence.Usa
