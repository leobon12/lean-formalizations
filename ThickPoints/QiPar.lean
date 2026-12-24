import ThickPoints.QiInv

/-! # M9: the choice of the parameters -/

set_option autoImplicit false
noncomputable section

namespace ThickPoints.Qi

variable {m : ℕ}

/-- The choice of the parameters: `η = 8C√K h` and `η` small in terms of `C`, `K`, `m`. -/
theorem par_of {C S lam h η : ℝ} {K : ℕ} (hC : 1 ≤ C) (hCm : 4 * (m : ℝ) + 1 ≤ C) (hS : 16 * C ≤ S) (hh : 0 < h) (hK : 64 * C + 2 ≤ K)
    (hη : η = 8 * C * √K * h) (hl : lam = S * √(1 + 4 * m * η ^ 2 / (K - 1))) (hs : η * (16 * K * C * (C + 2) + 256 * K ^ 2 * m ^ 2 + 4 * C + 4) ≤ 1) :
    Par m C S lam h η (4 * m * η ^ 2 / (K - 1)) K := by
  have hK0 : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hKp : (0 : ℝ) < K := by linarith
  have hS0 : 0 < S := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hsq : √(K : ℝ) ^ 2 = K := Real.sq_sqrt hKp.le
  have hsq8 : 8 ≤ √(K : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have hη0 : 0 < η := by rw [hη]; positivity
  have hηh : 64 * C * h ≤ η := by
    calc 64 * C * h = 8 * C * 8 * h := by ring
      _ ≤ 8 * C * √K * h := by gcongr
      _ = η := hη.symm
  have hhη : h ≤ η := le_trans (le_mul_of_one_le_left hh.le (by linarith)) hηh
  have p1 : 0 ≤ η * (16 * K * C * (C + 2)) := by positivity
  have p2 : 0 ≤ η * (256 * K ^ 2 * m ^ 2) := by positivity
  have p3 : 0 ≤ η * (4 * C) := by positivity
  have p4 : η * (16 * K * C * (C + 2)) + η * (256 * K ^ 2 * m ^ 2) + η * (4 * C) + η * 4 ≤ 1 := by
    rw [← mul_add, ← mul_add, ← mul_add]; exact hs
  have hη4 : η ≤ 1 / 4 := by linarith
  have ha : (0 : ℝ) ≤ 4 * m * η ^ 2 / (K - 1) := by positivity
  have hη2 : η ^ 2 ≤ 1 / 16 := by
    calc η ^ 2 ≤ (1 / 4) ^ 2 := by gcongr
      _ = 1 / 16 := by norm_num
  have haK : ((K : ℝ) - 1) * (4 * m * η ^ 2 / (K - 1)) = 4 * m * η ^ 2 := by field_simp
  have ha16 : 4 * m * η ^ 2 / (K - 1) ≤ η ^ 2 / 16 := by
    rw [div_le_iff₀ hK0]
    have : 64 * (m : ℝ) * η ^ 2 ≤ (K - 1) * η ^ 2 := by gcongr; linarith
    linarith
  have ha4 : 4 * m * η ^ 2 / (K - 1) ≤ 4 * m * η ^ 2 := div_le_self (by positivity) (by linarith)
  have e1 : η ^ 2 = 64 * C ^ 2 * (K * h ^ 2) := by rw [hη]; linear_combination (64 * C ^ 2 * h ^ 2) * hsq
  -- third order
  have t1 : K * (C * (C + 2) * η ^ 3) ≤ η ^ 2 / 16 := by
    calc K * (C * (C + 2) * η ^ 3) = (η * (16 * K * C * (C + 2))) * (η ^ 2 / 16) := by ring
      _ ≤ 1 * (η ^ 2 / 16) := by gcongr; linarith
      _ = η ^ 2 / 16 := one_mul _
  have t2 : K * (K * (4 * m * η ^ 2 / (K - 1)) ^ 2) ≤ η ^ 2 / 16 := by
    have h1 : η * (256 * K ^ 2 * m ^ 2) ≤ 1 := by linarith
    calc K * (K * (4 * m * η ^ 2 / (K - 1)) ^ 2) ≤ K * (K * (4 * m * η ^ 2) ^ 2) := by gcongr
      _ = (η * (256 * K ^ 2 * m ^ 2)) * (η * (η ^ 2 / 16)) := by ring
      _ ≤ 1 * (1 * (η ^ 2 / 16)) := by gcongr; linarith
      _ = η ^ 2 / 16 := by ring
  have t3 : C * (C + 2) * η ^ 3 ≤ η ^ 2 / 16 := by
    refine le_trans ?_ t1
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  have t4 : C * h * η ≤ η ^ 2 / 64 := by
    have := mul_le_mul_of_nonneg_right hηh hη0.le
    linarith [sq η]
  have t5 : K * (4 * h ^ 2 + C * h ^ 2) ≤ η ^ 2 * (5 / 64) := by
    rw [e1]
    have h0 : 0 ≤ K * h ^ 2 := by positivity
    have h1 : 4 + C ≤ 5 * C ^ 2 := by nlinarith only [hC]
    linarith [mul_le_mul_of_nonneg_right h1 h0]
  have hK2 : 2 ≤ K := by
    have : (2 : ℝ) ≤ K := by linarith
    exact_mod_cast this
  have hhalf : C * (1 / 2 : ℝ) ^ (K - 1) ≤ 1 / 16 := by
    have h1 : K ≤ 2 ^ (K - 1) := by have := Nat.lt_two_pow_self (n := K - 1); omega
    have h2 : (K : ℝ) ≤ 2 ^ (K - 1) := by exact_mod_cast h1
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨hC, hCm, hS, ?_, ?_, ?_, hh, hhη, ha, haK, hK2, by linarith, ?_, ?_⟩
  · rw [hl]; exact le_mul_of_one_le_right hS0.le (Real.one_le_sqrt.2 (by linarith))
  · rw [hl, mul_comm 2 S]
    refine mul_le_mul_of_nonneg_left ?_ hS0.le
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  · rw [hl, mul_div_cancel_left₀ _ hS0.ne', Real.sq_sqrt (by linarith)]
  · unfold qq
    rw [show ∀ a b c : ℝ, (K : ℝ) * (4 * h ^ 2 + a + b + c) = K * (4 * h ^ 2 + a) + K * b + K * c from fun a b c => by ring]
    linarith [sq_nonneg η]
  · have := mul_le_mul_of_nonneg_right hhalf (sq_nonneg η)
    have e : C * (((1 / 2 : ℝ) ^ (K - 1) * η + h) * η + (C + 2) * η ^ 3) =
        C * (1 / 2 : ℝ) ^ (K - 1) * η ^ 2 + C * h * η + C * (C + 2) * η ^ 3 := by ring
    rw [e]; linarith [sq_nonneg η]

end ThickPoints.Qi
