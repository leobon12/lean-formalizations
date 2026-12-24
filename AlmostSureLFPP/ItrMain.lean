import AlmostSureLFPP.ItrStep

/-!
# J5, part 2: counting of ratios, and the conclusion

`B i` is the finite set of levels of the band `i`, `κ j > 0` the ratio of the units at level `j`,
`bad` a set of levels which may not be used (at most a fifth of every band).
Every band has at least a fifth of usable levels with `κ ≤ k`, or with `κ⁻¹ ≤ k`, or (more than two
fifths) with `k < κ < k⁻¹`. Of `3 N` bands `N` are of the same type (`exists_same_type`).
`main` combines this with the iteration for both directions of the comparison.
-/

set_option autoImplicit false

namespace AlmostSureLFPP.Itr

open Finset

open Classical in
/-- Usable levels with `κ ≤ k`. -/
noncomputable def low (B : Finset ℕ) (bad : Set ℕ) (κ : ℕ → ℝ) (k : ℝ) : Finset ℕ :=
  B.filter fun j => j ∉ bad ∧ κ j ≤ k

open Classical in
/-- Usable levels with `κ⁻¹ ≤ k`. -/
noncomputable def high (B : Finset ℕ) (bad : Set ℕ) (κ : ℕ → ℝ) (k : ℝ) : Finset ℕ :=
  B.filter fun j => j ∉ bad ∧ (κ j)⁻¹ ≤ k

open Classical in
/-- Usable levels with `k < κ < k⁻¹`. -/
noncomputable def mid (B : Finset ℕ) (bad : Set ℕ) (κ : ℕ → ℝ) (k : ℝ) : Finset ℕ :=
  B.filter fun j => j ∉ bad ∧ k < κ j ∧ κ j < k⁻¹

open Classical in
/-- The levels of the band which may not be used. -/
noncomputable def badIn (B : Finset ℕ) (bad : Set ℕ) : Finset ℕ := B.filter fun j => j ∈ bad

/-- `J` can be used for one step with ratio bound `K` on the band `B`: at least a fifth of the band,
nonempty, no bad level, and `κ ≤ K` on `J`. -/
structure Usable (B : Finset ℕ) (bad : Set ℕ) (κ : ℕ → ℝ) (K : ℝ) (J : Finset ℕ) : Prop where
  subset : J ⊆ B
  nonempty : J.Nonempty
  fifth : B.card ≤ 5 * J.card
  not_bad : ∀ j ∈ J, j ∉ bad
  ratio_le : ∀ j ∈ J, κ j ≤ K

/-- The four sets cover the band. -/
theorem card_le_sum (B : Finset ℕ) (bad : Set ℕ) {κ : ℕ → ℝ} {k : ℝ} (hk : 0 < k)
    (hκ : ∀ j ∈ B, 0 < κ j) :
    B.card ≤ (low B bad κ k).card + (high B bad κ k).card + (mid B bad κ k).card
      + (badIn B bad).card := by
  classical
  have hsub : B ⊆ ((low B bad κ k ∪ high B bad κ k) ∪ mid B bad κ k) ∪ badIn B bad := by
    intro j hj
    simp only [low, high, mid, badIn, mem_union, mem_filter]
    by_cases hb : j ∈ bad
    · exact Or.inr ⟨hj, hb⟩
    · by_cases h1 : κ j ≤ k
      · exact Or.inl (Or.inl (Or.inl ⟨hj, hb, h1⟩))
      · by_cases h2 : (κ j)⁻¹ ≤ k
        · exact Or.inl (Or.inl (Or.inr ⟨hj, hb, h2⟩))
        · refine Or.inl (Or.inr ⟨hj, hb, not_le.1 h1, ?_⟩)
          exact (lt_inv_comm₀ hk (hκ j hj)).1 (not_le.1 h2)
  have h1 := card_le_card hsub
  have h2 := card_union_le ((low B bad κ k ∪ high B bad κ k) ∪ mid B bad κ k) (badIn B bad)
  have h3 := card_union_le (low B bad κ k ∪ high B bad κ k) (mid B bad κ k)
  have h4 := card_union_le (low B bad κ k) (high B bad κ k)
  omega

/-- If fewer than a fifth of the levels are usable with `κ ≤ k`, and fewer than a fifth with
`κ⁻¹ ≤ k`, then more than three fifths are bad or satisfy `k < κ < k⁻¹`. -/
theorem three_fifths_lt (B : Finset ℕ) (bad : Set ℕ) {κ : ℕ → ℝ} {k : ℝ} (hk : 0 < k)
    (hκ : ∀ j ∈ B, 0 < κ j) (hl : 5 * (low B bad κ k).card < B.card)
    (hh : 5 * (high B bad κ k).card < B.card) :
    3 * B.card < 5 * ((mid B bad κ k).card + (badIn B bad).card) := by
  have := card_le_sum B bad hk hκ
  omega

theorem usable_low {B : Finset ℕ} {bad : Set ℕ} {κ : ℕ → ℝ} {k : ℝ} (hB : B.Nonempty)
    (h : B.card ≤ 5 * (low B bad κ k).card) : Usable B bad κ k (low B bad κ k) := by
  classical
  have hpos := hB.card_pos
  exact ⟨filter_subset _ _, card_pos.1 (by omega), h, fun j hj => (mem_filter.1 hj).2.1,
    fun j hj => (mem_filter.1 hj).2.2⟩

theorem usable_high {B : Finset ℕ} {bad : Set ℕ} {κ : ℕ → ℝ} {k : ℝ} (hB : B.Nonempty)
    (h : B.card ≤ 5 * (high B bad κ k).card) :
    Usable B bad (fun j => (κ j)⁻¹) k (high B bad κ k) := by
  classical
  have hpos := hB.card_pos
  exact ⟨filter_subset _ _, card_pos.1 (by omega), h, fun j hj => (mem_filter.1 hj).2.1,
    fun j hj => (mem_filter.1 hj).2.2⟩

/-- The middle levels can be used in both directions. -/
theorem usable_mid {B : Finset ℕ} {bad : Set ℕ} {κ : ℕ → ℝ} {k : ℝ} (hk : 0 < k)
    (hB : B.Nonempty) (h : B.card ≤ 5 * (mid B bad κ k).card) :
    Usable B bad κ k⁻¹ (mid B bad κ k) ∧
      Usable B bad (fun j => (κ j)⁻¹) k⁻¹ (mid B bad κ k) := by
  classical
  have hpos := hB.card_pos
  have hne : (mid B bad κ k).Nonempty := card_pos.1 (by omega)
  refine ⟨⟨filter_subset _ _, hne, h, fun j hj => (mem_filter.1 hj).2.1,
    fun j hj => (mem_filter.1 hj).2.2.2.le⟩, ⟨filter_subset _ _, hne, h,
    fun j hj => (mem_filter.1 hj).2.1, fun j hj => ?_⟩⟩
  exact inv_anti₀ hk (mem_filter.1 hj).2.2.1.le

/-- **Counting.** Of `3 N` bands, `N` are rich in small ratios, or `N` are rich in large ratios, or
`N` have more than two fifths of usable levels with `k < κ < k⁻¹`. -/
theorem exists_same_type {N : ℕ} (B : ℕ → Finset ℕ) (bad : Set ℕ) {κ : ℕ → ℝ} {k : ℝ}
    (hk : 0 < k) (hκ : ∀ i < 3 * N, ∀ j ∈ B i, 0 < κ j)
    (hbad : ∀ i < 3 * N, 5 * (badIn (B i) bad).card ≤ (B i).card) :
    ∃ S ⊆ range (3 * N), S.card = N ∧
      ((∀ i ∈ S, (B i).card ≤ 5 * (low (B i) bad κ k).card) ∨
       (∀ i ∈ S, (B i).card ≤ 5 * (high (B i) bad κ k).card) ∨
       (∀ i ∈ S, 2 * (B i).card < 5 * (mid (B i) bad κ k).card)) := by
  classical
  let L := (range (3 * N)).filter fun i => (B i).card ≤ 5 * (low (B i) bad κ k).card
  let H := (range (3 * N)).filter fun i => (B i).card ≤ 5 * (high (B i) bad κ k).card
  let D := (range (3 * N)).filter fun i => 2 * (B i).card < 5 * (mid (B i) bad κ k).card
  have hcov : range (3 * N) ⊆ (L ∪ H) ∪ D := by
    intro i hi
    have hi' := mem_range.1 hi
    simp only [L, H, D, mem_union, mem_filter]
    by_cases h1 : (B i).card ≤ 5 * (low (B i) bad κ k).card
    · exact Or.inl (Or.inl ⟨hi, h1⟩)
    · by_cases h2 : (B i).card ≤ 5 * (high (B i) bad κ k).card
      · exact Or.inl (Or.inr ⟨hi, h2⟩)
      · refine Or.inr ⟨hi, ?_⟩
        have := three_fifths_lt (B i) bad hk (hκ i hi') (not_le.1 h1) (not_le.1 h2)
        have := hbad i hi'
        omega
  have h1 := card_le_card hcov
  have h2 := card_union_le (L ∪ H) D
  have h3 := card_union_le L H
  rw [card_range] at h1
  have hcases : N ≤ L.card ∨ N ≤ H.card ∨ N ≤ D.card := by omega
  rcases hcases with h | h | h
  · obtain ⟨S, hS, hc⟩ := exists_subset_card_eq h
    exact ⟨S, hS.trans (filter_subset _ _), hc, Or.inl fun i hi => (mem_filter.1 (hS hi)).2⟩
  · obtain ⟨S, hS, hc⟩ := exists_subset_card_eq h
    exact ⟨S, hS.trans (filter_subset _ _), hc,
      Or.inr (Or.inl fun i hi => (mem_filter.1 (hS hi)).2)⟩
  · obtain ⟨S, hS, hc⟩ := exists_subset_card_eq h
    exact ⟨S, hS.trans (filter_subset _ _), hc,
      Or.inr (Or.inr fun i hi => (mem_filter.1 (hS hi)).2)⟩

open Classical in
/-- The counting: if at most `N - 1` of the `3 N` bands are rich in small
ratios, and at most `N - 1` rich in large ratios, then in at least `N + 2` bands more than three
fifths of the levels are bad or satisfy `k < κ < k⁻¹`. -/
theorem card_good_bands {N : ℕ} (hN : 1 ≤ N) (B : ℕ → Finset ℕ) (bad : Set ℕ) {κ : ℕ → ℝ}
    {k : ℝ} (hk : 0 < k) (hκ : ∀ i < 3 * N, ∀ j ∈ B i, 0 < κ j)
    (hl : ((range (3 * N)).filter fun i =>
      (B i).card ≤ 5 * (low (B i) bad κ k).card).card ≤ N - 1)
    (hh : ((range (3 * N)).filter fun i =>
      (B i).card ≤ 5 * (high (B i) bad κ k).card).card ≤ N - 1) :
    N + 2 ≤ ((range (3 * N)).filter fun i =>
      3 * (B i).card < 5 * ((mid (B i) bad κ k).card + (badIn (B i) bad).card)).card := by
  let L := (range (3 * N)).filter fun i => (B i).card ≤ 5 * (low (B i) bad κ k).card
  let H := (range (3 * N)).filter fun i => (B i).card ≤ 5 * (high (B i) bad κ k).card
  let D := (range (3 * N)).filter fun i =>
    3 * (B i).card < 5 * ((mid (B i) bad κ k).card + (badIn (B i) bad).card)
  have hcov : range (3 * N) ⊆ (L ∪ H) ∪ D := by
    intro i hi
    simp only [L, H, D, mem_union, mem_filter]
    by_cases h1 : (B i).card ≤ 5 * (low (B i) bad κ k).card
    · exact Or.inl (Or.inl ⟨hi, h1⟩)
    · by_cases h2 : (B i).card ≤ 5 * (high (B i) bad κ k).card
      · exact Or.inl (Or.inr ⟨hi, h2⟩)
      · exact Or.inr ⟨hi, three_fifths_lt (B i) bad hk (hκ i (mem_range.1 hi))
          (not_le.1 h1) (not_le.1 h2)⟩
  have h1 := card_le_card hcov
  have h2 := card_union_le (L ∪ H) D
  have h3 := card_union_le L H
  rw [card_range] at h1
  change L.card ≤ N - 1 at hl
  change H.card ≤ N - 1 at hh
  change N + 2 ≤ D.card
  omega

/-- Markov's inequality for levels: if the average of `p` over the band is at most `p₁ / 5`, then
at most a fifth of the levels have `p j > p₁`. -/
theorem card_badIn_le (B : Finset ℕ) {p : ℕ → ℝ} {p₁ : ℝ} (hp₁ : 0 < p₁) (hp : ∀ j ∈ B, 0 ≤ p j)
    (hav : ∑ j ∈ B, p j ≤ p₁ / 5 * B.card) :
    5 * (badIn B {j | p₁ < p j}).card ≤ B.card := by
  classical
  have h1 : (badIn B {j | p₁ < p j}).card • p₁ ≤ ∑ j ∈ badIn B {j | p₁ < p j}, p j :=
    card_nsmul_le_sum _ _ _ fun j hj => le_of_lt (mem_filter.1 hj).2
  have h2 : ∑ j ∈ badIn B {j | p₁ < p j}, p j ≤ ∑ j ∈ B, p j :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j hj _ => hp j hj
  rw [nsmul_eq_mul] at h1
  have h3 : p₁ * (5 * ((badIn B {j | p₁ < p j}).card : ℝ)) ≤ p₁ * B.card := by linarith
  exact_mod_cast le_of_mul_le_mul_left h3 hp₁

/-- One direction: `N` steps along the bands of `S`, all with the ratio bound `K`. -/
theorem iterate_usable {P : ℕ → ℝ → Prop} {e ζ lam K C₀ : ℝ} {M N : ℕ} {S : Finset ℕ}
    {J : ℕ → Finset ℕ} {B : ℕ → Finset ℕ} {bad : Set ℕ} {κ : ℕ → ℝ}
    (hS : S ⊆ range M) (hc : S.card = N) (h0 : P 0 C₀)
    (hskip : ∀ i < M, ∀ c, P i c → P (i + 1) c) (hJ : ∀ i ∈ S, Usable (B i) bad κ K (J i))
    (hstep : ∀ i < M, ∀ J, Usable (B i) bad κ K J → ∀ n < N, P i (itr e ζ lam K C₀ n) →
      P (i + 1) (step e ζ lam (itr e ζ lam K C₀ n) K)) :
    P M (itr e ζ lam K C₀ N) := by
  subst hc
  exact iterate_select hS h0 hskip fun i hi n hn =>
    hstep i (mem_range.1 (hS hi)) (J i) (hJ i hi) n hn

/-- **J5.** Given the fraction `0 < lam ≤ 1` of improvable length, the first comparison factor `C₀`
and `u > 0`, there are errors `e, ζ > 0`, a window `v > 0`, a factor `cm < 1` and a number `N ≥ 1`
with the following property. Take `3 N` nonempty bands of levels, ratios `κ > 0`, and a set `bad`
with at most a fifth of the levels of each band. Let `P i c` and `Q i c` be any two properties
("the comparison in the first, second direction holds with factor `c` and the errors which are
allowed after the bands `0, …, i-1`"), which hold for `i = 0`, `c = C₀`, pass from `i` to `i + 1`,
and allow one contraction step on a band `B i` with any set `J` of usable levels on which `κ ≤ K`
(for `P`), `κ⁻¹ ≤ K` (for `Q`), `K = (1 + v)⁻¹` or `K = 1 + v`. Then after all bands
* `P` holds with the factor `cm < 1`, or
* `Q` holds with the factor `cm < 1`, or
* `P` and `Q` both hold with the factor `1 + u`. -/
theorem main {lam C₀ u : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hC : 0 ≤ C₀) (hu : 0 < u) :
    ∃ (e ζ v cm : ℝ) (N : ℕ), 0 < e ∧ 0 < ζ ∧ 0 < v ∧ v ≤ 1 ∧ v ≤ u ∧ 0 < cm ∧ cm < 1 ∧ 1 ≤ N ∧
      ∀ (B : ℕ → Finset ℕ) (bad : Set ℕ) (κ : ℕ → ℝ),
        (∀ i < 3 * N, (B i).Nonempty) → (∀ i < 3 * N, ∀ j ∈ B i, 0 < κ j) →
        (∀ i < 3 * N, 5 * (badIn (B i) bad).card ≤ (B i).card) →
        ∀ P Q : ℕ → ℝ → Prop, P 0 C₀ → Q 0 C₀ →
        (∀ i < 3 * N, ∀ c, P i c → P (i + 1) c) → (∀ i < 3 * N, ∀ c, Q i c → Q (i + 1) c) →
        (∀ c c', c ≤ c' → P (3 * N) c → P (3 * N) c') →
        (∀ c c', c ≤ c' → Q (3 * N) c → Q (3 * N) c') →
        (∀ i < 3 * N, ∀ K, K = (1 + v)⁻¹ ∨ K = 1 + v → ∀ J, Usable (B i) bad κ K J →
          ∀ n < N, P i (itr e ζ lam K C₀ n) →
            P (i + 1) (step e ζ lam (itr e ζ lam K C₀ n) K)) →
        (∀ i < 3 * N, ∀ K, K = (1 + v)⁻¹ ∨ K = 1 + v →
          ∀ J, Usable (B i) bad (fun j => (κ j)⁻¹) K J →
          ∀ n < N, Q i (itr e ζ lam K C₀ n) →
            Q (i + 1) (step e ζ lam (itr e ζ lam K C₀ n) K)) →
        P (3 * N) cm ∨ Q (3 * N) cm ∨ (P (3 * N) (1 + u) ∧ Q (3 * N) (1 + u)) := by
  obtain ⟨e, ζ, v, cm, N, he, hζ, hv, hv1, hvu, hcm, hcm1, hN, hall⟩ :=
    exists_constants h0 h1 hC hu
  refine ⟨e, ζ, v, cm, N, he, hζ, hv, hv1, hvu, hcm, hcm1, hN, ?_⟩
  intro B bad κ hB hκ hbad P Q hP0 hQ0 hPs hQs hPm hQm hP hQ
  have hk : 0 < (1 + v)⁻¹ := by positivity
  have hsmall : itr e ζ lam (1 + v)⁻¹ C₀ N ≤ cm :=
    (hall e ζ he.le le_rfl hζ.le le_rfl (itr e ζ lam (1 + v)⁻¹ C₀) (fun _ => (1 + v)⁻¹) le_rfl
      (fun _ _ => hk.le) fun _ _ => le_rfl).1 fun _ _ => le_rfl
  have hlarge : itr e ζ lam (1 + v) C₀ N ≤ 1 + u :=
    ((hall e ζ he.le le_rfl hζ.le le_rfl (itr e ζ lam (1 + v) C₀) (fun _ => 1 + v) le_rfl
      (fun _ _ => by linarith) fun _ _ => le_rfl).2 fun _ _ => le_rfl).le
  obtain ⟨S, hS, hc, h | h | h⟩ := exists_same_type B bad hk hκ hbad
  · refine Or.inl (hPm _ _ hsmall ?_)
    exact iterate_usable hS hc hP0 hPs
      (fun i hi => usable_low (hB i (mem_range.1 (hS hi))) (h i hi))
      fun i hi => hP i hi _ (Or.inl rfl)
  · refine Or.inr (Or.inl (hQm _ _ hsmall ?_))
    exact iterate_usable hS hc hQ0 hQs
      (fun i hi => usable_high (hB i (mem_range.1 (hS hi))) (h i hi))
      fun i hi => hQ i hi _ (Or.inl rfl)
  · have hmid : ∀ i ∈ S, Usable (B i) bad κ (1 + v) (mid (B i) bad κ (1 + v)⁻¹) ∧
        Usable (B i) bad (fun j => (κ j)⁻¹) (1 + v) (mid (B i) bad κ (1 + v)⁻¹) := by
      intro i hi
      have := usable_mid hk (hB i (mem_range.1 (hS hi)))
        (show (B i).card ≤ 5 * (mid (B i) bad κ (1 + v)⁻¹).card by have := h i hi; omega)
      rwa [inv_inv] at this
    refine Or.inr (Or.inr ⟨hPm _ _ hlarge ?_, hQm _ _ hlarge ?_⟩)
    · exact iterate_usable hS hc hP0 hPs (fun i hi => (hmid i hi).1)
        fun i hi => hP i hi _ (Or.inr rfl)
    · exact iterate_usable hS hc hQ0 hQs (fun i hi => (hmid i hi).2)
        fun i hi => hQ i hi _ (Or.inr rfl)

end AlmostSureLFPP.Itr
