import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# Lemma 11.15 (`lem:extremal`), first part: two lemmas on sequences

`balance` (Step 1): if `T_{j+3} ≤ T'_j ≤ T_j` and `T` does not decrease too much between `m` and `2m+3`, then `T'_j < 2^{-1000γ} T_j` for few `j` only.
`decay` (Step 3): if `T_{j+3} ≤ 2^{-κ} T_j` for most `j`, then `T_j` is exponentially small for `j ≥ 3m/2`. The product `T_j T_{j+1} T_{j+2}` replaces the residue classes modulo `3` of the text.
-/

set_option autoImplicit false
open Set

namespace NonposCharge.Proofs.Ext

theorem tpos (x : ℝ) : (0 : ℝ) < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) _

theorem sum_three_step (f : ℕ → ℝ) (m n : ℕ) : ∑ i ∈ Finset.range n, (f (m + i) - f (m + i + 3)) =
    f m + f (m + 1) + f (m + 2) - f (m + n) - f (m + n + 1) - f (m + n + 2) := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, add_zero]; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show m + (n + 1) = m + n + 1 by ring, show m + n + 1 + 1 = m + n + 2 by ring, show m + n + 1 + 2 = m + n + 3 by ring]
    ring

theorem anti_from {T : ℕ → ℝ} {m : ℕ} (h : ∀ j, m ≤ j → T (j + 1) ≤ T j) {i j : ℕ} (hi : m ≤ i) (hij : i ≤ j) : T j ≤ T i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (h n (hi.trans hn)).trans ih

/-- Step 1. -/
theorem balance {T T' : ℕ → ℝ} {m : ℕ} {γ a : ℝ} (hγ : 0 < γ) (hmono : ∀ j, m ≤ j → T (j + 1) ≤ T j) (h3 : ∀ j, m ≤ j → T (j + 3) ≤ T' j)
    (hlow : ∀ j, m ≤ j → j ≤ 2 * m + 3 → (2 : ℝ) ^ (-(γ * (2 * m + 3))) ≤ T j) (hA : T m ≤ (2 : ℝ) ^ a) (hm : 9 * γ + 3 * a ≤ 4 * γ * m) :
    ({j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ T' j < (2 : ℝ) ^ (-(1000 * γ)) * T j}.ncard : ℝ) ≤ m / 100 := by
  classical
  set f : ℕ → ℝ := fun j => Real.logb 2 (T j) with hf
  have hpos : ∀ j, m ≤ j → j ≤ 2 * m + 3 → 0 < T j := fun j h1 h2 => (tpos _).trans_le (hlow j h1 h2)
  have hup : ∀ j, m ≤ j → j ≤ 2 * m + 3 → f j ≤ a := fun j h1 h2 => by
    rw [hf, Real.logb_le_iff_le_rpow (by norm_num) (hpos j h1 h2)]
    exact (anti_from hmono le_rfl h1).trans hA
  have hdn : ∀ j, m ≤ j → j ≤ 2 * m + 3 → -(γ * (2 * m + 3)) ≤ f j := fun j h1 h2 => by
    rw [hf, Real.le_logb_iff_rpow_le (by norm_num) (hpos j h1 h2)]
    exact hlow j h1 h2
  set F := (Finset.range (m + 1)).filter fun i => T' (m + i) < (2 : ℝ) ^ (-(1000 * γ)) * T (m + i) with hF
  have hsub : {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ T' j < (2 : ℝ) ^ (-(1000 * γ)) * T j} ⊆ ((F.image (m + ·) : Finset ℕ) : Set ℕ) := by
    rintro j ⟨h1, h2, h4⟩
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨j - m, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩, by omega⟩)
    rwa [show m + (j - m) = j by omega]
  have hcard : {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ T' j < (2 : ℝ) ^ (-(1000 * γ)) * T j}.ncard ≤ F.card :=
    (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans (by rw [Set.ncard_coe_finset]; exact Finset.card_image_le)
  have hterm : ∀ i ∈ Finset.range (m + 1), 0 ≤ f (m + i) - f (m + i + 3) := fun i hi => by
    have hi' := Finset.mem_range.1 hi
    refine sub_nonneg.2 (Real.logb_le_logb_of_le (by norm_num) (hpos _ (by omega) (by omega)) ?_)
    exact anti_from hmono (by omega) (by omega)
  have hbad : ∀ i ∈ F, 1000 * γ ≤ f (m + i) - f (m + i + 3) := fun i hi => by
    obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
    have hi' := Finset.mem_range.1 hi1
    have hp := hpos (m + i) (by omega) (by omega)
    have h1 : T (m + i + 3) ≤ (2 : ℝ) ^ (-(1000 * γ)) * T (m + i) := (h3 _ (by omega)).trans hi2.le
    have h2 : f (m + i + 3) ≤ -(1000 * γ) + f (m + i) := by
      refine (Real.logb_le_logb_of_le (by norm_num) (hpos _ (by omega) (by omega)) h1).trans_eq ?_
      rw [Real.logb_mul (tpos _).ne' hp.ne', Real.logb_rpow (by norm_num) (by norm_num)]
    linarith
  have hsum : (F.card : ℝ) * (1000 * γ) ≤ ∑ i ∈ Finset.range (m + 1), (f (m + i) - f (m + i + 3)) := by
    rw [← nsmul_eq_mul]
    exact (Finset.card_nsmul_le_sum F _ _ hbad).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi _ => hterm i hi)
  rw [sum_three_step] at hsum
  have e1 := hup m le_rfl (by omega)
  have e2 := hup (m + 1) (by omega) (by omega)
  have e3 := hup (m + 2) (by omega) (by omega)
  have e4 := hdn (m + (m + 1)) (by omega) (by omega)
  have e5 := hdn (m + (m + 1) + 1) (by omega) (by omega)
  have e6 := hdn (m + (m + 1) + 2) (by omega) (by omega)
  have h7 : (F.card : ℝ) * (1000 * γ) ≤ 10 * γ * m := by linarith
  have h8 : (F.card : ℝ) ≤ m / 100 := by
    refine le_of_mul_le_mul_right (h7.trans_eq ?_) (show (0 : ℝ) < 1000 * γ by positivity)
    ring
  exact (Nat.cast_le.2 hcard).trans h8

/-- Step 3. -/
theorem decay {T : ℕ → ℝ} {m : ℕ} {κ a : ℝ} (hκ : 0 < κ) (hT0 : ∀ j, m ≤ j → 0 ≤ T j) (hmono : ∀ j, m ≤ j → T (j + 1) ≤ T j) {G : ℕ → Prop}
    (hG : ∀ j, m ≤ j → j ≤ 2 * m → G j → T (j + 3) ≤ (2 : ℝ) ^ (-κ) * T j)
    (hbad : ({j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ ¬ G j}.ncard : ℝ) ≤ m / 50) (hA : T m ≤ (2 : ℝ) ^ a) (ha : a ≤ κ / 15 * m) (hm : 25 ≤ m)
    {j : ℕ} (hj : 3 * m ≤ 2 * j) (hj' : j ≤ 2 * m) : T j ≤ (2 : ℝ) ^ (-(κ / 15 * m)) := by
  classical
  set F : ℕ → Finset ℕ := fun n => (Finset.range n).filter fun i => G (m + i) with hF
  have key : ∀ n, n ≤ m + 1 → T (m + n) * T (m + n + 1) * T (m + n + 2) ≤ (2 : ℝ) ^ (3 * a - κ * (F n).card) := by
    intro n
    induction n with
    | zero =>
      intro _
      have h1 : T (m + 1) ≤ (2 : ℝ) ^ a := (hmono m le_rfl).trans hA
      have h2 : T (m + 2) ≤ (2 : ℝ) ^ a := (hmono (m + 1) (by omega)).trans h1
      have e : (2 : ℝ) ^ (3 * a - κ * ((F 0).card : ℝ)) = (2 : ℝ) ^ a * (2 : ℝ) ^ a * (2 : ℝ) ^ a := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1; simp [hF]; ring
      rw [e]
      exact mul_le_mul (mul_le_mul hA h1 (hT0 _ (by omega)) (tpos _).le) h2 (hT0 _ (by omega)) (mul_pos (tpos _) (tpos _)).le
    | succ n ih =>
      intro hn
      have ih := ih (by omega)
      have p1 := hT0 (m + n) (by omega)
      have p2 := hT0 (m + n + 1) (by omega)
      have p3 := hT0 (m + n + 2) (by omega)
      have h12 : 0 ≤ T (m + n + 1) * T (m + n + 2) := mul_nonneg p2 p3
      rw [show m + (n + 1) = m + n + 1 by ring, show m + n + 1 + 1 = m + n + 2 by ring, show m + n + 1 + 2 = m + n + 3 by ring]
      by_cases hg : G (m + n)
      · have hc : (F (n + 1)).card = (F n).card + 1 := by
          simp only [hF, Finset.range_add_one, Finset.filter_insert, hg, ite_true]
          rw [Finset.card_insert_of_notMem (by simp)]
        rw [hc]
        have h1 := hG (m + n) (by omega) (by omega) hg
        calc T (m + n + 1) * T (m + n + 2) * T (m + n + 3) ≤ T (m + n + 1) * T (m + n + 2) * ((2 : ℝ) ^ (-κ) * T (m + n)) :=
              mul_le_mul_of_nonneg_left h1 h12
          _ = (2 : ℝ) ^ (-κ) * (T (m + n) * T (m + n + 1) * T (m + n + 2)) := by ring
          _ ≤ (2 : ℝ) ^ (-κ) * (2 : ℝ) ^ (3 * a - κ * (F n).card) := mul_le_mul_of_nonneg_left ih (tpos _).le
          _ = _ := by rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
      · have hc : F (n + 1) = F n := by
          simp only [hF, Finset.range_add_one, Finset.filter_insert, hg, ite_false]
        rw [hc]
        refine le_trans ?_ ih
        have h1 : T (m + n + 3) ≤ T (m + n) := anti_from hmono (by omega) (by omega)
        calc _ ≤ T (m + n + 1) * T (m + n + 2) * T (m + n) := mul_le_mul_of_nonneg_left h1 h12
          _ = _ := by ring
  have hcount : ∀ n, n ≤ m + 1 → (n : ℝ) - m / 50 ≤ (F n).card := fun n hn => by
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.range n) fun i => G (m + i)
    rw [Finset.card_range] at h1
    have h2 : ((Finset.range n).filter fun i => ¬ G (m + i)).card ≤ {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ ¬ G j}.ncard := by
      rw [← Finset.card_image_of_injective _ (add_right_injective m), ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard ?_ ((Set.finite_Icc m (2 * m)).subset fun j hj => ⟨hj.1, hj.2.1⟩)
      intro k hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hk)
      obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
      have := Finset.mem_range.1 hi1
      exact ⟨Nat.le_add_right _ _, show m + i ≤ 2 * m by omega, hi2⟩
    have h3 : (n : ℝ) = (F n).card + ((Finset.range n).filter fun i => ¬ G (m + i)).card := by exact_mod_cast h1.symm
    have h4 := (Nat.cast_le (α := ℝ)).2 h2
    linarith
  obtain ⟨n, rfl⟩ : ∃ n, j = m + n + 2 := ⟨j - m - 2, by omega⟩
  have h1 := key n (by omega)
  have h2 := hcount n (by omega)
  have h0 := hT0 (m + n + 2) (by omega)
  have hm' : (25 : ℝ) ≤ m := by exact_mod_cast hm
  have hn : (m : ℝ) ≤ 2 * n + 4 := by exact_mod_cast (by omega : m ≤ 2 * n + 4)
  have hc : 2 / 5 * (m : ℝ) ≤ (F n).card := by linarith
  have h3 : T (m + n + 2) ^ 3 ≤ ((2 : ℝ) ^ (-(κ / 15 * m))) ^ 3 := by
    calc T (m + n + 2) ^ 3 = T (m + n + 2) * T (m + n + 2) * T (m + n + 2) := by ring
      _ ≤ T (m + n) * T (m + n + 1) * T (m + n + 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (anti_from hmono (by omega) (by omega)) (hmono _ (by omega)) h0 (hT0 _ (by omega))) h0
      _ ≤ _ := h1
      _ ≤ (2 : ℝ) ^ (-(κ / 15 * m) * 3) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have := mul_le_mul_of_nonneg_left hc hκ.le
          linarith
      _ = _ := by rw [Real.rpow_mul (by norm_num)]; norm_cast
  exact le_of_pow_le_pow_left₀ (by norm_num) (tpos _).le h3

end NonposCharge.Proofs.Ext
