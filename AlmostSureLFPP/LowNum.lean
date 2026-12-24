import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Step J18 (lower tail by percolation), part 3: the constants
-/

set_option autoImplicit false
noncomputable section

namespace AlmostSureLFPP.Low

/-- the constant `c` of J18 -/
def cJ (ψ C₀ : ℝ) : ℝ := min 1 (min (Real.log 2 / 8) (Real.log 2 / (2 * ψ ^ 2 * C₀)))

/-- the constant `C` of J18 -/
def CJ (d : ℕ) (C₀ : ℝ) : ℝ := 7 ^ d * (2 + C₀) + Real.exp 2

theorem cJ_pos {ψ C₀ : ℝ} (hψ : 0 < ψ) (hC : 0 < C₀) : 0 < cJ ψ C₀ := by
  have : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact lt_min one_pos (lt_min (by positivity) (by positivity))

theorem CJ_pos (d : ℕ) {C₀ : ℝ} (hC : 0 < C₀) : 0 < CJ d C₀ := by unfold CJ; positivity

/-- `2^{(d-cB²)m} = 2^{dm} e^{-cB² m log 2}` -/
theorem rpow_split (d m : ℕ) (x : ℝ) : (2 : ℝ) ^ (((d : ℝ) - x) * m) = 2 ^ (d * m) * Real.exp (-(x * m * Real.log 2)) := by
  rw [Real.rpow_def_of_pos two_pos, ← Real.rpow_natCast 2 (d * m), Real.rpow_def_of_pos two_pos, ← Real.exp_add]
  push_cast
  ring_nf

/-- The right side is `≥ 1` if `n ≤ 2` or `B = 0`. -/
theorem one_le_rhs (d m : ℕ) {ψ C₀ R B n : ℝ} (hψ : 0 < ψ) (hC : 0 < C₀) (hR : 1 ≤ R) (hn : 0 < n) (h : n ≤ 2 ∨ B = 0) :
    1 ≤ CJ d C₀ * R ^ d * ((2 : ℝ) ^ (d * m) * Real.exp (-(cJ ψ C₀ * n)) + (2 : ℝ) ^ (((d : ℝ) - cJ ψ C₀ * B ^ 2) * m)) := by
  have hc := cJ_pos hψ hC
  have hc1 : cJ ψ C₀ ≤ 1 := min_le_left _ _
  have hR1 : 1 ≤ R ^ d := one_le_pow₀ hR
  have h2 : (1 : ℝ) ≤ 2 ^ (d * m) := one_le_pow₀ one_le_two
  have hC2 : Real.exp 2 ≤ CJ d C₀ := le_add_of_nonneg_left (by positivity)
  have key : Real.exp (-2) ≤ (2 : ℝ) ^ (d * m) * Real.exp (-(cJ ψ C₀ * n)) + (2 : ℝ) ^ (((d : ℝ) - cJ ψ C₀ * B ^ 2) * m) := by
    rcases h with h | h
    · have h3 : Real.exp (-2) ≤ Real.exp (-(cJ ψ C₀ * n)) := Real.exp_le_exp.2 (by nlinarith)
      have h4 : (0 : ℝ) < (2 : ℝ) ^ (((d : ℝ) - cJ ψ C₀ * B ^ 2) * m) := Real.rpow_pos_of_pos two_pos _
      nlinarith [Real.exp_pos (-(cJ ψ C₀ * n))]
    · have h3 : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
      have h4 : (0 : ℝ) < (2 : ℝ) ^ (d * m) * Real.exp (-(cJ ψ C₀ * n)) := by positivity
      rw [rpow_split, h]
      norm_num
      linarith
  have hCp := (CJ_pos d hC).le
  have hR0 : 0 ≤ R := by linarith
  calc (1 : ℝ) = Real.exp 2 * 1 * Real.exp (-2) := by rw [mul_one, ← Real.exp_add]; norm_num
    _ ≤ _ := by gcongr

/-- The exponent of the union bound for the coarse field. -/
theorem exponent_le {ψ C₀ B : ℝ} {m : ℕ} (hψ : 0 < ψ) (hC : 0 < C₀) (hm : 1 ≤ m) :
    cJ ψ C₀ * B ^ 2 * m * Real.log 2 ≤ (B * m * Real.log 2 / ψ) ^ 2 / (C₀ * (m + 1)) := by
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : cJ ψ C₀ ≤ Real.log 2 / (2 * ψ ^ 2 * C₀) := (min_le_right _ _).trans (min_le_right _ _)
  calc cJ ψ C₀ * B ^ 2 * m * Real.log 2 ≤ Real.log 2 / (2 * ψ ^ 2 * C₀) * B ^ 2 * m * Real.log 2 := by gcongr
    _ = (B ^ 2 * Real.log 2 ^ 2 * m) / (ψ ^ 2 * C₀) * (1 / 2) := by field_simp
    _ ≤ (B ^ 2 * Real.log 2 ^ 2 * m) / (ψ ^ 2 * C₀) * (m / (m + 1)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_div_iff₀ two_pos (by linarith)]
      linarith
    _ = _ := by field_simp

/-- The sum of the two union bounds. -/
theorem sum_le (d m : ℕ) {ψ C₀ R B n a a' : ℝ} (hψ : 0 < ψ) (hC : 0 < C₀) (hR : 1 ≤ R) (hn : 0 < n) (hm : 1 ≤ m) (ha : a ≤ 7 ^ d * (R ^ d * (2 ^ m) ^ d)) (ha' : a' ≤ 7 ^ d * (R ^ d * (2 ^ m) ^ d)) :
    a * (2 * Real.exp (-(Real.log 2 / 8 * n))) + a' * (C₀ * Real.exp (-((B * m * Real.log 2 / ψ) ^ 2 / (C₀ * (m + 1))))) ≤
      CJ d C₀ * R ^ d * ((2 : ℝ) ^ (d * m) * Real.exp (-(cJ ψ C₀ * n)) + (2 : ℝ) ^ (((d : ℝ) - cJ ψ C₀ * B ^ 2) * m)) := by
  have hR0 : 0 < R := by linarith
  rw [rpow_split]
  rw [← pow_mul, mul_comm m d] at ha ha'
  have h1 : Real.exp (-(Real.log 2 / 8 * n)) ≤ Real.exp (-(cJ ψ C₀ * n)) := by
    refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hn.le))
  have h2 : Real.exp (-((B * m * Real.log 2 / ψ) ^ 2 / (C₀ * (m + 1)))) ≤ Real.exp (-(cJ ψ C₀ * B ^ 2 * m * Real.log 2)) :=
    Real.exp_le_exp.2 (neg_le_neg (exponent_le hψ hC hm))
  have hC1 : 7 ^ d * 2 ≤ CJ d C₀ := by unfold CJ; nlinarith [Real.exp_pos 2, pow_pos (show (0 : ℝ) < 7 by norm_num) d]
  have hC2 : 7 ^ d * C₀ ≤ CJ d C₀ := by unfold CJ; nlinarith [Real.exp_pos 2, pow_pos (show (0 : ℝ) < 7 by norm_num) d]
  calc _ ≤ 7 ^ d * (R ^ d * 2 ^ (d * m)) * (2 * Real.exp (-(cJ ψ C₀ * n))) + 7 ^ d * (R ^ d * 2 ^ (d * m)) * (C₀ * Real.exp (-(cJ ψ C₀ * B ^ 2 * m * Real.log 2))) := by gcongr
    _ = 7 ^ d * 2 * (R ^ d * (2 ^ (d * m) * Real.exp (-(cJ ψ C₀ * n)))) + 7 ^ d * C₀ * (R ^ d * (2 ^ (d * m) * Real.exp (-(cJ ψ C₀ * B ^ 2 * m * Real.log 2)))) := by ring
    _ ≤ CJ d C₀ * (R ^ d * (2 ^ (d * m) * Real.exp (-(cJ ψ C₀ * n)))) + CJ d C₀ * (R ^ d * (2 ^ (d * m) * Real.exp (-(cJ ψ C₀ * B ^ 2 * m * Real.log 2)))) := by gcongr
    _ = _ := by ring

end AlmostSureLFPP.Low
