import ConformalDimension.Radial.Interfaces

/-!
# Elementary product, counting and reindexing lemmas for blueprint B §B11 (packet PB-12, part 5)

* `ofReal_prod_rpow_le_sum`: factors in `[0, 1]`, a set `Good` of at least `m` indices where `v_j^p ≤ g_j` ⇒
  `(∏_I v_j)^p ≤ Σ_{|G| = m} ∏_{j ∈ G} g_j` (blueprint B §B11 "Assembly": keep the first `m` good factors);
* `rpow_add_le_two_rpow`: `(x + y)^p ≤ 2^p (x^p + y^p)`;
* `lintegral_prod_add_le`: `E ∏_{j ∈ G} (A + B_j) ≤ (A + b)^{|G|}` when `E ∏_{j ∈ H} B_j ≤ b^{|H|}` for all `H ⊆ G`
  (expansion of the product, blueprint B §B11 "Expectation over a fixed set");
* counting: a bad count `≥ δn` splits into three counts `≥ δn/3` (`three_counts`), the complement gives `≥ ⌈(1−δ)n⌉`
  good indices (`ceil_le_card_good`);
* reindexing: `j ↦ j − 1` (`card_filter_Icc_eq_range`) and `j ↦ n + 1 − j` (`card_filter_reflect`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ConformalDimension.Radial.PB12

/-- **Keeping the first `m` good factors.** -/
theorem ofReal_prod_rpow_le_sum {I Good : Finset ℕ} (hGood : Good ⊆ I) {m : ℕ} (hm : m ≤ Good.card)
    {v g : ℕ → ℝ} {p : ℝ} (hp : 0 ≤ p) (hv0 : ∀ j ∈ I, 0 ≤ v j) (hv1 : ∀ j ∈ I, v j ≤ 1)
    (hg0 : ∀ j ∈ I, 0 ≤ g j) (hvg : ∀ j ∈ Good, v j ^ p ≤ g j) :
    ENNReal.ofReal ((∏ j ∈ I, v j) ^ p) ≤ ∑ G ∈ I.powersetCard m, ∏ j ∈ G, ENNReal.ofReal (g j) := by
  obtain ⟨G₀, hG₀, hcard⟩ := Finset.exists_subset_card_eq hm
  have hG₀I : G₀ ⊆ I := hG₀.trans hGood
  have hmem : G₀ ∈ I.powersetCard m := Finset.mem_powersetCard.2 ⟨hG₀I, hcard⟩
  refine le_trans ?_ (Finset.single_le_sum (f := fun G => ∏ j ∈ G, ENNReal.ofReal (g j))
    (fun _ _ => zero_le) hmem)
  have h1 : ∏ j ∈ I, v j ≤ ∏ j ∈ G₀, v j := by
    rw [← Finset.prod_sdiff hG₀I]
    have hA : ∏ j ∈ I \ G₀, v j ≤ 1 :=
      Finset.prod_le_one₀ (fun j hj => hv0 j (Finset.mem_sdiff.1 hj).1) (fun j hj => hv1 j (Finset.mem_sdiff.1 hj).1)
    have hB : 0 ≤ ∏ j ∈ G₀, v j := Finset.prod_nonneg fun j hj => hv0 j (hG₀I hj)
    nlinarith
  have h2 : (∏ j ∈ I, v j) ^ p ≤ ∏ j ∈ G₀, g j := by
    calc (∏ j ∈ I, v j) ^ p ≤ (∏ j ∈ G₀, v j) ^ p :=
          Real.rpow_le_rpow (Finset.prod_nonneg fun j hj => hv0 j hj) h1 hp
      _ = ∏ j ∈ G₀, v j ^ p := (Real.finsetProd_rpow G₀ v (fun j hj => hv0 j (hG₀I hj)) p).symm
      _ ≤ ∏ j ∈ G₀, g j :=
          Finset.prod_le_prod₀ (fun j hj => Real.rpow_nonneg (hv0 j (hG₀I hj)) p) fun j hj => hvg j (hG₀ hj)
  rw [← ENNReal.ofReal_prod_of_nonneg (fun j hj => hg0 j (hG₀I hj))]
  exact ENNReal.ofReal_le_ofReal h2

/-- `(x + y)^p ≤ 2^p (x^p + y^p)` for `x, y, p ≥ 0`. -/
theorem rpow_add_le_two_rpow {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) :
    (x + y) ^ p ≤ 2 ^ p * (x ^ p + y ^ p) := by
  have hm : x + y ≤ 2 * max x y := by linarith [le_max_left x y, le_max_right x y]
  have hmax : max x y ^ p ≤ x ^ p + y ^ p := by
    rcases le_total x y with h | h
    · rw [max_eq_right h]; linarith [Real.rpow_nonneg hx p]
    · rw [max_eq_left h]; linarith [Real.rpow_nonneg hy p]
  calc (x + y) ^ p ≤ (2 * max x y) ^ p := Real.rpow_le_rpow (by positivity) hm hp
    _ = 2 ^ p * max x y ^ p := Real.mul_rpow (by norm_num) (le_max_of_le_left hx)
    _ ≤ 2 ^ p * (x ^ p + y ^ p) := mul_le_mul_of_nonneg_left hmax (by positivity)

/-- **Expectation of a product of sums**: `E ∏_{j ∈ G} (A + B_j) ≤ (A + b)^{|G|}` when every sub-product satisfies
`E ∏_{j ∈ H} B_j ≤ b^{|H|}`. -/
theorem lintegral_prod_add_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (G : Finset ℕ)
    {B : ℕ → Ω → ℝ≥0∞} (hB : ∀ j, Measurable (B j)) (A b : ℝ≥0∞)
    (hb : ∀ H ⊆ G, ∫⁻ ω, ∏ j ∈ H, B j ω ∂μ ≤ b ^ H.card) :
    ∫⁻ ω, ∏ j ∈ G, (A + B j ω) ∂μ ≤ (A + b) ^ G.card := by
  have e : ∀ ω, ∏ j ∈ G, (A + B j ω) = ∑ H ∈ G.powerset, (∏ j ∈ H, B j ω) * A ^ (G \ H).card := by
    intro ω
    have := Finset.prod_add (s := G) (fun j => B j ω) (fun _ => A)
    simp only [Finset.prod_const] at this
    rw [← this]
    exact Finset.prod_congr rfl fun j _ => add_comm _ _
  simp_rw [e]
  have hm : ∀ H : Finset ℕ, Measurable fun ω => ∏ j ∈ H, B j ω := fun H =>
    Finset.measurable_prod H fun j _ => hB j
  rw [lintegral_finsetSum _ (fun H _ => (hm H).mul_const _)]
  have hbA : (A + b) ^ G.card = ∑ H ∈ G.powerset, b ^ H.card * A ^ (G \ H).card := by
    have := Finset.prod_add (s := G) (fun _ => b) (fun _ => A)
    simp only [Finset.prod_const] at this
    rw [← this, add_comm]
  rw [hbA]
  refine Finset.sum_le_sum fun H hH => ?_
  rw [lintegral_mul_const _ (hm H)]
  exact mul_le_mul_left (hb H (Finset.mem_powerset.1 hH)) _

/-- A count `≥ δn` of indices failing one of three conditions forces one of the three failure counts to be
`≥ δn/3`. -/
theorem three_counts {I : Finset ℕ} {A B C : ℕ → Prop} [DecidablePred A] [DecidablePred B] [DecidablePred C]
    {x : ℝ}
    (h : x ≤ ((I.filter fun j => ¬(A j ∧ B j ∧ C j)).card : ℝ)) :
    x / 3 ≤ ((I.filter fun j => ¬A j).card : ℝ) ∨ x / 3 ≤ ((I.filter fun j => ¬B j).card : ℝ) ∨
      x / 3 ≤ ((I.filter fun j => ¬C j).card : ℝ) := by
  have hsub : (I.filter fun j => ¬(A j ∧ B j ∧ C j)) ⊆
      (I.filter fun j => ¬A j) ∪ (I.filter fun j => ¬B j) ∪ (I.filter fun j => ¬C j) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_union] at hj ⊢
    tauto
  have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hc' : ((I.filter fun j => ¬(A j ∧ B j ∧ C j)).card : ℝ) ≤
      ((I.filter fun j => ¬A j).card : ℝ) + ((I.filter fun j => ¬B j).card : ℝ) +
        ((I.filter fun j => ¬C j).card : ℝ) := by exact_mod_cast hc
  by_contra hne
  push Not at hne
  linarith [hne.1, hne.2.1, hne.2.2]

/-- Fewer than `δn` bad indices among `n` leave at least `⌈(1−δ)n⌉` good ones. -/
theorem ceil_le_card_good {I : Finset ℕ} {n : ℕ} (hI : I.card = n) {good : ℕ → Prop} [DecidablePred good] {δ : ℝ}
    (h : ¬(δ * n ≤ ((I.filter fun j => ¬good j).card : ℝ))) :
    ⌈(1 - δ) * n⌉₊ ≤ (I.filter good).card := by
  have hsum := Finset.card_filter_add_card_filter_not (s := I) (p := fun j => good j)
  rw [hI] at hsum
  push Not at h
  have hsum' : ((I.filter good).card : ℝ) + ((I.filter fun j => ¬good j).card : ℝ) = n := by
    exact_mod_cast hsum
  exact Nat.ceil_le.2 (by linarith)

/-- `⌈(1−δ)n⌉ ≤ n` for `δ ≥ 0`. -/
theorem ceil_le_n {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) : ⌈(1 - δ) * n⌉₊ ≤ n :=
  Nat.ceil_le.2 (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])

/-- Reindexing `j ↦ j − 1` from `{1, …, n}` to `{0, …, n − 1}`. -/
theorem card_filter_Icc_eq_range (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.Icc 1 n).filter fun j => P (j - 1)).card = ((Finset.range n).filter P).card := by
  refine Finset.card_nbij' (fun j => j - 1) (fun i => i + 1) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_Icc, mem_ofPred_eq, Finset.mem_range] at hj ⊢
    exact ⟨by omega, hj.2⟩
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_Icc, mem_ofPred_eq, Finset.mem_range] at hi ⊢
    exact ⟨by omega, by simpa using hi.2⟩
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_Icc, mem_ofPred_eq] at hj
    simp only
    omega
  · intro i _
    simp

/-- Reflection `j ↦ n + 1 − j` of `{1, …, n}`: decreasing points `A − jℓ` become increasing points
`(A − (n+1)ℓ) + jℓ`. -/
theorem card_filter_reflect (n : ℕ) (P : ℝ → Prop) [DecidablePred P] (A ℓ : ℝ) :
    ((Finset.Icc 1 n).filter fun j : ℕ => P (A - j * ℓ)).card =
      ((Finset.Icc 1 n).filter fun j : ℕ => P (A - (n + 1) * ℓ + j * ℓ)).card := by
  refine Finset.card_nbij' (fun j => n + 1 - j) (fun j => n + 1 - j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_Icc, mem_ofPred_eq] at hj ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hc : ((n + 1 - j : ℕ) : ℝ) = (n : ℝ) + 1 - j := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hc]
    convert hj.2 using 2
    ring
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_Icc, mem_ofPred_eq] at hj ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hc : ((n + 1 - j : ℕ) : ℝ) = (n : ℝ) + 1 - j := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hc]
    convert hj.2 using 2
    ring
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_Icc, mem_ofPred_eq] at hj
    simp only
    omega
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_Icc, mem_ofPred_eq] at hj
    simp only
    omega

end ConformalDimension.Radial.PB12
