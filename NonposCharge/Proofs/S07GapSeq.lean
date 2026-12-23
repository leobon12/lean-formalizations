import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Lemma 7.8 (`lem:nogap`), part 3: sequences of real numbers

`exists_contact` is Step 1 of the proof (contact indices), for abstract positive sequences: `a = a_n`, `A = A_n`, `C = 𝒞_n`, `R = R_n`. `tendsto_logb_max` is the growth of `R_n`.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology Set

namespace NonposCharge.Proofs.S07Gap

/-- `u_n = 2^{-χn+o(n)}` gives `|log₂ u_n + χ n| ≤ δ n + M` for all `n`. -/
theorem exists_linear_bound {u : ℕ → ℝ} {χ : ℝ} (h : Tendsto (fun n : ℕ => Real.logb 2 (u n) / n) atTop (𝓝 (-χ))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, |Real.logb 2 (u n) + χ * n| ≤ δ * n + M := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 h δ hδ)
  have hM0 : ∀ j, 0 ≤ |Real.logb 2 (u j) + χ * j| := fun j => abs_nonneg _
  refine ⟨∑ j ∈ Finset.range (n₀ + 1), |Real.logb 2 (u j) + χ * j|, Finset.sum_nonneg fun j _ => hM0 j, fun n => ?_⟩
  have hS := Finset.sum_nonneg fun j (_ : j ∈ Finset.range (n₀ + 1)) => hM0 j
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  rcases le_or_gt n n₀ with hn | hn
  · have h1 := Finset.single_le_sum (f := fun j : ℕ => |Real.logb 2 (u j) + χ * j|) (fun j _ => hM0 j) (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
    have : 0 ≤ δ * n := by positivity
    linarith
  · have hn' : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt hn
    have h1 := (hn₀ n hn.le).le
    rw [Real.dist_eq, sub_neg_eq_add, show Real.logb 2 (u n) / n + χ = (Real.logb 2 (u n) + χ * n) / n by field_simp, abs_div, abs_of_pos hn',
      div_le_iff₀ hn'] at h1
    linarith

/-- Step 1: contact indices. If `A_N ≥ 2^{gN} 𝒞_N` for infinitely many `N`, there are infinitely many `j` with `𝒞_j = a_j`, `R_j ≥ 2^{gj/2}` and `A_j ≥ 2^{-δj} R_j 𝒞_j`. -/
theorem exists_contact {a A C R : ℕ → ℝ} {χ η κ g : ℝ} (hη : 0 < η) (hχη : η ≤ χ) (hκ : 0 ≤ κ) (hg : 0 < g)
    (ha : ∀ n, 0 < a n) (hC : ∀ n, 0 < C n) (hR1 : ∀ n, 1 ≤ R n)
    (hRle : ∀ n j, j ≤ n → A j / C j ≤ R n) (hRmono : ∀ m n, m ≤ n → R m ≤ R n) (hRex : ∀ n, R n = 1 ∨ ∃ j ≤ n, R n = A j / C j)
    (hCex : ∀ n, ∃ j ≤ n, C n = a j * (2 : ℝ) ^ (-(χ - η) * ((n : ℝ) - j)) ∧ C j = a j)
    (hla : Tendsto (fun n : ℕ => Real.logb 2 (a n) / n) atTop (𝓝 (-χ))) (hlC : Tendsto (fun n : ℕ => Real.logb 2 (C n) / n) atTop (𝓝 (-χ)))
    (hAadd : ∀ j k, A (j + k) ≤ (2 : ℝ) ^ (κ * k) * A j)
    (hgap : ∃ᶠ N : ℕ in atTop, (2 : ℝ) ^ (g * N) ≤ A N / C N) {δ : ℝ} (hδ : 0 < δ) :
    ∃ᶠ j : ℕ in atTop, C j = a j ∧ (2 : ℝ) ^ (g / 2 * j) ≤ R j ∧ (2 : ℝ) ^ (-δ * j) * (R j * C j) ≤ A j := by
  have h12 : (1 : ℝ) < 2 := one_lt_two
  set κ' : ℝ := κ + χ with hκ'
  have hκ'0 : 0 < κ' := by rw [hκ']; linarith
  -- the proportion of `k`
  set θ : ℝ := min (1 / 2) (min (δ / (2 * κ')) (g / (4 * κ'))) with hθ
  have hθ0 : 0 < θ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hθ1 : θ ≤ 1 / 2 := min_le_left _ _
  have hθ2 : κ' * (2 * θ) ≤ δ := by
    have := (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _) : θ ≤ δ / (2 * κ'))
    linarith
  have hθ3 : κ' * (2 * θ) ≤ g / 2 := by
    have := (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _) : θ ≤ g / (4 * κ'))
    linarith
  obtain ⟨M₁, hM₁, h1⟩ := exists_linear_bound hla (show 0 < η * θ / 4 by positivity)
  obtain ⟨M₂, hM₂, h2⟩ := exists_linear_bound hlC (show 0 < η * θ / 4 by positivity)
  refine frequently_atTop.2 fun J => ?_
  -- a large index `N'`
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (max (2 * J : ℝ) ((M₁ + M₂) / (η * θ / 2)))
  have hn1 : (2 * J : ℝ) ≤ n₀ := (le_max_left _ _).trans hn₀
  have hn2 : M₁ + M₂ ≤ η * θ / 2 * n₀ := by
    have := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans hn₀)
    linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.logb 2 (R n₀) / g)
  obtain ⟨N, hN, hgN⟩ := frequently_atTop.1 hgap (max N₀ 1)
  have hNR : (2 : ℝ) ^ (g * N) ≤ R N := hgN.trans (hRle N N le_rfl)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (le_max_right _ _).trans hN
  have hRn : R n₀ < (2 : ℝ) ^ (g * N) := by
    rw [← Real.logb_lt_iff_lt_rpow h12 (one_pos.trans_le (hR1 _))]
    have h3 : (N₀ : ℝ) ≤ N := by exact_mod_cast (le_max_left _ _).trans hN
    have := (div_lt_iff₀ hg).1 (hN₀.trans_le h3)
    linarith
  have hgt1 : 1 < R N := (hR1 n₀).trans_lt (hRn.trans_le hNR)
  obtain ⟨N', hN'N, hRN'⟩ := (hRex N).resolve_left hgt1.ne'
  have hRR : R N ≤ R N' := hRN'.le.trans (hRle N' N' le_rfl)
  have hn₀N' : n₀ < N' := by
    by_contra hcon
    exact absurd (hRR.trans (hRmono _ _ (not_lt.1 hcon))) (not_le.2 (hRn.trans_le hNR))
  obtain ⟨j, hj, hCj, hCa⟩ := hCex N'
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
  have hn₀' : (n₀ : ℝ) ≤ j + k := by exact_mod_cast hn₀N'.le
  -- `k ≤ θ (j + k)`
  have hlogC : Real.logb 2 (C (j + k)) = Real.logb 2 (a j) + -(χ - η) * k := by
    rw [hCj, Real.logb_mul (ha j).ne' (Real.rpow_pos_of_pos two_pos _).ne', Real.logb_rpow two_pos h12.ne']
    push_cast; ring
  have hkθ : (k : ℝ) ≤ θ * (j + k) := by
    have e1 := (abs_le.1 (h1 j)).1
    have e2 := (abs_le.1 (h2 (j + k))).2
    rw [hlogC] at e2
    push_cast at e2
    have e3 : η * θ / 4 * j ≤ η * θ / 4 * (j + k) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e4 : η * θ / 2 * n₀ ≤ η * θ / 2 * (j + k) := mul_le_mul_of_nonneg_left hn₀' (by positivity)
    have e5 : η * k ≤ η * (θ * (j + k)) := by nlinarith
    exact le_of_mul_le_mul_left e5 hη
  have hkj : (k : ℝ) ≤ 2 * θ * j := by nlinarith
  have hjJ : J ≤ j := by
    have : (J : ℝ) ≤ j := by nlinarith
    exact_mod_cast this
  -- the lower bound for `A_j`
  have hRpos : 0 < R (j + k) := one_pos.trans_le (hR1 _)
  have hAN : R (j + k) * C (j + k) ≤ A (j + k) := by
    have e1 : R (j + k) ≤ A (j + k) / C (j + k) := (hRmono _ _ hN'N).trans hRN'.le
    exact (le_div_iff₀ (hC _)).1 e1
  have hlow : (2 : ℝ) ^ (-(κ' * (2 * θ)) * j) * (R (j + k) * a j) ≤ A j := by
    have e1 : (2 : ℝ) ^ (-(χ - η) * k) * (R (j + k) * a j) ≤ (2 : ℝ) ^ (κ * k) * A j := by
      refine le_trans (le_of_eq ?_) (hAN.trans (hAadd j k))
      rw [hCj]; push_cast; rw [show (j : ℝ) + k - j = k by ring]; ring
    have e2 : (2 : ℝ) ^ (-(κ' * k)) * (R (j + k) * a j) ≤ A j := by
      have e3 : (2 : ℝ) ^ (-(κ' * k)) ≤ (2 : ℝ) ^ (-(κ * k)) * (2 : ℝ) ^ (-(χ - η) * k) := by
        rw [← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le h12.le ?_
        have : 0 ≤ η * k := by positivity
        rw [hκ']; linarith
      calc _ ≤ (2 : ℝ) ^ (-(κ * k)) * (2 : ℝ) ^ (-(χ - η) * k) * (R (j + k) * a j) :=
            mul_le_mul_of_nonneg_right e3 (mul_pos hRpos (ha j)).le
        _ = (2 : ℝ) ^ (-(κ * k)) * ((2 : ℝ) ^ (-(χ - η) * k) * (R (j + k) * a j)) := by ring
        _ ≤ (2 : ℝ) ^ (-(κ * k)) * ((2 : ℝ) ^ (κ * k) * A j) := mul_le_mul_of_nonneg_left e1 (Real.rpow_pos_of_pos two_pos _).le
        _ = A j := by rw [← mul_assoc, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    refine le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h12.le ?_) (mul_pos hRpos (ha j)).le) e2
    have := mul_le_mul_of_nonneg_left hkj hκ'0.le
    linarith
  have hRj : R j ≤ R (j + k) := hRmono _ _ (Nat.le_add_right _ _)
  refine ⟨j, hjJ, hCa, ?_, ?_⟩
  · refine le_trans ?_ (hRle j j le_rfl)
    rw [hCa, le_div_iff₀ (ha j)]
    refine le_trans ?_ hlow
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (ha j).le
    have e1 : (2 : ℝ) ^ (g * j) ≤ R (j + k) := by
      refine le_trans (Real.rpow_le_rpow_of_exponent_le h12.le (mul_le_mul_of_nonneg_left ?_ hg.le)) (hNR.trans hRR)
      have : (j + k : ℕ) ≤ N := hN'N
      have : ((j : ℝ) + k) ≤ N := by exact_mod_cast this
      linarith
    calc (2 : ℝ) ^ (g / 2 * j) ≤ (2 : ℝ) ^ (-(κ' * (2 * θ)) * j + g * j) := by
          refine Real.rpow_le_rpow_of_exponent_le h12.le ?_
          have := mul_le_mul_of_nonneg_right hθ3 hj0
          linarith
      _ = (2 : ℝ) ^ (-(κ' * (2 * θ)) * j) * (2 : ℝ) ^ (g * j) := Real.rpow_add two_pos _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left e1 (Real.rpow_pos_of_pos two_pos _).le
  · refine le_trans ?_ hlow
    rw [hCa]
    refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le h12.le ?_) (mul_le_mul_of_nonneg_right hRj (ha j).le)
      (mul_pos (one_pos.trans_le (hR1 j)) (ha j)).le (Real.rpow_pos_of_pos two_pos _).le
    have := mul_le_mul_of_nonneg_right hθ2 hj0
    linarith

/-- The growth of `R_n`: if `A_n` and `𝒞_n` have the same exponent, then `R_n = 2^{o(n)}`. -/
theorem tendsto_logb_R {A C R : ℕ → ℝ} {χ : ℝ} (hA : ∀ n, 0 < A n) (hC : ∀ n, 0 < C n) (hR1 : ∀ n, 1 ≤ R n)
    (hRex : ∀ n, R n = 1 ∨ ∃ j ≤ n, R n = A j / C j)
    (hlA : Tendsto (fun n : ℕ => Real.logb 2 (A n) / n) atTop (𝓝 (-χ))) (hlC : Tendsto (fun n : ℕ => Real.logb 2 (C n) / n) atTop (𝓝 (-χ))) :
    Tendsto (fun n : ℕ => Real.logb 2 (R n) / n) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨M₁, hM₁, h1⟩ := exists_linear_bound hlA (show 0 < ε / 4 by positivity)
  obtain ⟨M₂, hM₂, h2⟩ := exists_linear_bound hlC (show 0 < ε / 4 by positivity)
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt ((M₁ + M₂) / (ε / 2))
  refine ⟨max n₀ 1, fun n hn => ?_⟩
  have hn1 : (0 : ℝ) < n := by exact_mod_cast (le_max_right _ _).trans hn
  have hn2 : M₁ + M₂ < ε / 2 * n := by
    have h3 : (n₀ : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
    have := (div_lt_iff₀ (by positivity)).1 (hn₀.trans_le h3)
    linarith
  have h0 : 0 ≤ Real.logb 2 (R n) := Real.logb_nonneg one_lt_two (hR1 n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hn1]
  rcases hRex n with h | ⟨j, hj, h⟩
  · rw [h, Real.logb_one]; positivity
  · have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
    rw [h, Real.logb_div (hA j).ne' (hC j).ne']
    have e1 := (abs_le.1 (h1 j)).2
    have e2 := (abs_le.1 (h2 j)).1
    have e3 : ε / 4 * j ≤ ε / 4 * n := mul_le_mul_of_nonneg_left hj' (by positivity)
    linarith

end NonposCharge.Proofs.S07Gap
