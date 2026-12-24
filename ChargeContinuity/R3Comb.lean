import ChargeContinuity.SkelRNum
import ChargeContinuity.SkelDef

/-!
# `StR3`, part 1: counting

* `card_pair`: how many `k`-subsets contain two given points.
* `half_good`: if every point has at most `m` bad partners and `2k²m ≤ N - 1`, at least half of the `k`-subsets contain no bad pair.
* `card_mul_le`: disjoint time intervals on each of which a monotone function grows by at least `c`.
* `exists_inT`: `H k² (1+n)² 2^{-κn} ≤ 1` for `n ≥ Φ(k)`, `Φ ∈ 𝒯`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory

namespace ChargeContinuity.R3

section Pairs
variable {α : Type*}

open Classical in
theorem card_pair {S : Finset α} {k : ℕ} {z z' : α} (hz : z ∈ S) (hz' : z' ∈ S) (hne : z ≠ z') :
    ((S.powersetCard k).filter fun T => z ∈ T ∧ z' ∈ T).card * (S.card * (S.card - 1)) ≤ k * (k - 1) * S.card.choose k := by
  have h2 : ({z, z'} : Finset α).card = 2 := Finset.card_pair hne
  have hsub : ({z, z'} : Finset α) ⊆ S := by
    intro x hx; rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hz
    · rwa [Finset.mem_singleton.1 hx]
  have hN : 2 ≤ S.card := h2 ▸ Finset.card_le_card hsub
  have hsubT : ∀ T : Finset α, z ∈ T ∧ z' ∈ T → ({z, z'} : Finset α) ⊆ T := fun T hT x hx => by
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hT.1
    · rw [Finset.mem_singleton.1 hx]; exact hT.2
  by_cases hk : k < 2
  · have : ((S.powersetCard k).filter fun T => z ∈ T ∧ z' ∈ T) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun T hT h => ?_
      have := Finset.card_le_card (hsubT T h)
      rw [h2, (Finset.mem_powersetCard.1 hT).2] at this; omega
    rw [this]; simp
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  obtain ⟨M, hM⟩ : ∃ M, S.card = M + 2 := ⟨S.card - 2, by omega⟩
  have h1 : ((S.powersetCard (j + 2)).filter fun T => z ∈ T ∧ z' ∈ T).card ≤ M.choose j := by
    have h3 : (S \ {z, z'}).card = M := by rw [Finset.card_sdiff_of_subset hsub, h2, hM]; omega
    rw [← h3, ← Finset.card_powersetCard]
    refine Finset.card_le_card_of_injOn (fun T => T \ {z, z'}) (fun T hT => ?_) fun T hT T' hT' h => ?_
    · obtain ⟨hT, hT2⟩ := Finset.mem_filter.1 hT
      obtain ⟨hT, hT1⟩ := Finset.mem_powersetCard.1 hT
      refine Finset.mem_coe.2 (Finset.mem_powersetCard.2 ⟨Finset.sdiff_subset_sdiff hT le_rfl, ?_⟩)
      rw [Finset.card_sdiff_of_subset (hsubT T hT2), h2, hT1]; omega
    · have e := Finset.sdiff_union_of_subset (hsubT T (Finset.mem_filter.1 hT).2)
      have e' := Finset.sdiff_union_of_subset (hsubT T' (Finset.mem_filter.1 hT').2)
      rw [← e, ← e']; exact congrArg (· ∪ {z, z'}) h
  have e1 := Nat.add_one_mul_choose_eq (M + 1) (j + 1)
  have e2 := Nat.add_one_mul_choose_eq M j
  rw [hM]
  calc _ ≤ M.choose j * ((M + 2) * (M + 2 - 1)) := Nat.mul_le_mul_right _ h1
    _ = (M + 2) * ((M + 1) * M.choose j) := by rw [show M + 2 - 1 = M + 1 by omega]; ring
    _ = (M + 1 + 1) * ((M + 1).choose (j + 1) * (j + 1)) := by rw [e2]
    _ = ((M + 1 + 1) * (M + 1).choose (j + 1)) * (j + 1) := by ring
    _ = _ := by rw [e1, show j + 2 - 1 = j + 1 by omega]; ring

open Classical in
/-- **At least half of the `k`-subsets contain no bad pair.** `B z z'` is not symmetric. -/
theorem half_good {S : Finset α} {B : α → α → Prop} {L : Finset α → Prop} (hL : ∀ T, L T ↔ ∀ z ∈ T, ∀ z' ∈ T, z ≠ z' → ¬ B z z') {m : ℝ} {k : ℕ} (hm : ∀ z ∈ S, ((S.filter fun z' => z ≠ z' ∧ B z z').card : ℝ) ≤ m) (hN : 2 ≤ S.card)
    (h : 2 * (k : ℝ) ^ 2 * m ≤ S.card - 1) : S.card.choose k ≤ 2 * ((S.powersetCard k).filter fun T => L T).card := by
  set G := (S.powersetCard k).filter fun T => L T with hG
  set X := (S.powersetCard k).filter fun T => ¬ L T with hX
  have h0 : G.card + X.card = S.card.choose k := by rw [← Finset.card_powersetCard]; exact Finset.card_filter_add_card_filter_not _
  let E : Finset (α × α) := S.biUnion fun z => (S.filter fun z' => z ≠ z' ∧ B z z').image fun z' => (z, z')
  have hE : (E.card : ℝ) ≤ S.card * m := by
    calc (E.card : ℝ) ≤ ∑ z ∈ S, (((S.filter fun z' => z ≠ z' ∧ B z z').image fun z' => (z, z')).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ z ∈ S, m := Finset.sum_le_sum fun z hz => (Nat.cast_le.2 Finset.card_image_le).trans (hm z hz)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hE' : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2 := fun e he => by
    obtain ⟨z, hz, h1⟩ := Finset.mem_biUnion.1 he
    obtain ⟨z', h2, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h2
    exact ⟨hz, h3, h4.1⟩
  have hsub : X ⊆ E.biUnion fun e => (S.powersetCard k).filter fun T => e.1 ∈ T ∧ e.2 ∈ T := fun T hT => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hT
    rw [hL] at h2; push Not at h2
    obtain ⟨z, hz, z', hz', hne, hB⟩ := h2
    have hTS := (Finset.mem_powersetCard.1 h1).1
    refine Finset.mem_biUnion.2 ⟨(z, z'), Finset.mem_biUnion.2 ⟨z, hTS hz, Finset.mem_image.2 ⟨z', Finset.mem_filter.2 ⟨hTS hz', hne, hB⟩, rfl⟩⟩, Finset.mem_filter.2 ⟨h1, hz, hz'⟩⟩
  have h3 : X.card * (S.card * (S.card - 1)) ≤ E.card * (k * (k - 1) * S.card.choose k) := by
    calc _ ≤ (∑ e ∈ E, ((S.powersetCard k).filter fun T => e.1 ∈ T ∧ e.2 ∈ T).card) * (S.card * (S.card - 1)) := Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
      _ ≤ _ := by
        rw [Finset.sum_mul, ← smul_eq_mul (a := E.card), ← Finset.sum_const]
        exact Finset.sum_le_sum fun e he => card_pair (hE' e he).1 (hE' e he).2.1 (hE' e he).2.2
  have h4 : (X.card : ℝ) * (S.card * (S.card - 1)) ≤ E.card * (k ^ 2 * S.card.choose k) := by
    have h5 : X.card * (S.card * (S.card - 1)) ≤ E.card * (k ^ 2 * S.card.choose k) :=
      h3.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))))
    have h6 : ((X.card * (S.card * (S.card - 1)) : ℕ) : ℝ) ≤ ((E.card * (k ^ 2 * S.card.choose k) : ℕ) : ℝ) := Nat.cast_le.2 h5
    push_cast [Nat.cast_sub (show 1 ≤ S.card by omega)] at h6
    exact h6
  have hN' : (2 : ℝ) ≤ S.card := by exact_mod_cast hN
  have h7 : 2 * (X.card : ℝ) ≤ S.card.choose k := by
    have hpos : (0 : ℝ) < S.card * (S.card - 1) := by nlinarith
    refine le_of_mul_le_mul_right ?_ hpos
    have hC : (0 : ℝ) ≤ S.card.choose k := Nat.cast_nonneg _
    calc 2 * (X.card : ℝ) * (S.card * (S.card - 1)) ≤ 2 * (E.card * (k ^ 2 * S.card.choose k)) := by linarith
      _ ≤ 2 * (S.card * m * (k ^ 2 * S.card.choose k)) := by gcongr
      _ = S.card.choose k * S.card * (2 * k ^ 2 * m) := by ring
      _ ≤ S.card.choose k * S.card * (S.card - 1) := by gcongr
      _ = _ := by ring
  have h8 : 2 * X.card ≤ S.card.choose k := by exact_mod_cast h7
  omega

end Pairs

/-- **Disjoint intervals.** `ℓ` is monotone, it grows by at least `c` on each of the disjoint intervals `[α_i,β_i]`, and its values there are in `[L₀,L₁]`: there are at most `(L₁-L₀)/c` intervals. -/
theorem card_mul_le {ι : Type*} (s : Finset ι) {α β : ι → ℝ} {ℓ : ℝ → ℝ} {T₀ T₁ L₀ L₁ c : ℝ} (hℓ : MonotoneOn ℓ (Icc T₀ T₁)) (hL : L₀ ≤ L₁) (hα : ∀ i ∈ s, T₀ ≤ α i ∧ α i ≤ β i ∧ β i ≤ T₁)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (Icc (α i) (β i)) (Icc (α j) (β j))) (hc : ∀ i ∈ s, c ≤ ℓ (β i) - ℓ (α i)) (h0 : ∀ i ∈ s, L₀ ≤ ℓ (α i)) (h1 : ∀ i ∈ s, ℓ (β i) ≤ L₁) : s.card * c ≤ L₁ - L₀ := by
  have hd' : (s : Set ι).PairwiseDisjoint fun i => Ioo (ℓ (α i)) (ℓ (β i)) := fun i hi j hj hij => by
    have key : ∀ i ∈ s, ∀ j ∈ s, β i < α j → Disjoint (Ioo (ℓ (α i)) (ℓ (β i))) (Ioo (ℓ (α j)) (ℓ (β j))) := fun i hi j hj h => by
      have h2 : ℓ (β i) ≤ ℓ (α j) := hℓ ⟨(hα i hi).1.trans (hα i hi).2.1, (hα i hi).2.2⟩ ⟨(hα j hj).1, (hα j hj).2.1.trans (hα j hj).2.2⟩ h.le
      exact disjoint_left.2 fun x hx hx' => absurd (hx.2.trans_le h2) (not_lt.2 hx'.1.le)
    rcases lt_or_ge (β i) (α j) with h | h
    · exact key i hi j hj h
    rcases lt_or_ge (β j) (α i) with h' | h'
    · exact (key j hj i hi h').symm
    · exact absurd (hd i hi j hj hij) (not_disjoint_iff.2 ⟨max (α i) (α j), ⟨le_max_left _ _, max_le (hα i hi).2.1 h⟩, ⟨le_max_right _ _, max_le h' (hα j hj).2.1⟩⟩)
  have h2 : volume (⋃ i ∈ s, Ioo (ℓ (α i)) (ℓ (β i))) ≤ volume (Icc L₀ L₁) := measure_mono (iUnion₂_subset fun i hi x hx => ⟨(h0 i hi).trans hx.1.le, hx.2.le.trans (h1 i hi)⟩)
  rw [measure_biUnion_finset hd' fun _ _ => measurableSet_Ioo, Real.volume_Icc] at h2
  have h3 : ENNReal.ofReal (∑ i ∈ s, (ℓ (β i) - ℓ (α i))) ≤ ENNReal.ofReal (L₁ - L₀) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i hi => sub_nonneg.2 (hℓ ⟨(hα i hi).1, (hα i hi).2.1.trans (hα i hi).2.2⟩ ⟨(hα i hi).1.trans (hα i hi).2.1, (hα i hi).2.2⟩ (hα i hi).2.1)]
    simpa only [Real.volume_Ioo] using h2
  rw [ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 hL)] at h3
  refine le_trans ?_ h3
  rw [← nsmul_eq_mul]; exact Finset.card_nsmul_le_sum _ _ _ hc

open A1 (InT)

/-- `H k² (1+n)² 2^{-κn} ≤ 1` for `n ≥ Wk` -/
theorem exists_inT {H κ : ℝ} (hH : 0 ≤ H) (hκ : 0 < κ) : ∃ Φ : ℝ → ℝ, InT Φ ∧ ∀ k n : ℕ, 1 ≤ k → Φ k ≤ n → H * (k : ℝ) ^ 2 * (1 + n) ^ 2 * (2 : ℝ) ^ (-(κ * n)) ≤ 1 := by
  set V := 1 + 8 / κ with hV
  have hV0 : 0 < 8 / κ := by positivity
  have hV1 : 1 ≤ V := by linarith
  set H' := 1 + H * V ^ 2 with hH'
  have hH0 : 0 ≤ H * V ^ 2 := by positivity
  have hH1 : 1 ≤ H' := by linarith
  have hW : 0 < 8 * H' / κ := by positivity
  refine ⟨fun x => (1 + 8 * H' / κ) * x, InT.id.const_mul (by linarith), fun k n hk hn => ?_⟩
  set y := (2 : ℝ) ^ (κ * n / 4) with hy
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hy0 : 0 < y := by positivity
  have hy1 : 1 ≤ y := Real.one_le_rpow (by norm_num) (by positivity)
  have h1 : κ * n / 4 / 2 ≤ y := SkelR.Num.half_le_two_rpow _
  have h2 : 1 + (n : ℝ) ≤ V * y := by
    have : (n : ℝ) = 8 / κ * (κ * n / 4 / 2) := by field_simp; ring
    rw [hV, add_mul, one_mul]
    exact add_le_add hy1 (this.le.trans (by gcongr))
  have h3 : H' * k ≤ y := by
    refine le_trans ?_ h1
    have h4 : 8 * H' / κ * k ≤ n := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hκ] at h4
    linarith
  have h5 : (2 : ℝ) ^ (-(κ * n)) = (y ^ 4)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), hy, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 2; push_cast; ring
  rw [h5, mul_inv_le_iff₀ (by positivity), one_mul]
  have h6 : H * V ^ 2 ≤ H' ^ 2 := by nlinarith
  calc H * (k : ℝ) ^ 2 * (1 + n) ^ 2 ≤ H * k ^ 2 * (V * y) ^ 2 := by gcongr
    _ = (H * V ^ 2) * k ^ 2 * y ^ 2 := by ring
    _ ≤ H' ^ 2 * k ^ 2 * y ^ 2 := by gcongr
    _ = (H' * k) ^ 2 * y ^ 2 := by ring
    _ ≤ y ^ 2 * y ^ 2 := by gcongr
    _ = y ^ 4 := by ring

end ChargeContinuity.R3
