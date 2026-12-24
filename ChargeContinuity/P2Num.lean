import ChargeContinuity.SkelDef

/-!
# `StP2`: the numbers

`k = ⌊n/4⌋`: the level `2^{-k}` at which the end points are left and joined lies between `10 A^{-⌊n/2⌋}` and `e^{-ε}/20`, `ε = c₀δn ≤ n/16`.
-/

set_option autoImplicit false
noncomputable section
open ChargeContinuity.Skel

namespace ChargeContinuity.P2

theorem num_rad {A : ℝ} (hA : 2 ≤ A) {n : ℕ} (hn : 48 ≤ n) : 10 * A⁻¹ ^ (n / 2) ≤ msh (n / 4) := by
  have h1 : A⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos hA
  have h2 : (0 : ℝ) ≤ A⁻¹ := by positivity
  calc 10 * A⁻¹ ^ (n / 2) ≤ 10 * (2 : ℝ)⁻¹ ^ (n / 2) := by gcongr
    _ ≤ 10 * (2 : ℝ)⁻¹ ^ (n / 4 + 4) := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by norm_num)
    _ = 10 / 16 * msh (n / 4) := by rw [msh, pow_add]; norm_num; ring
    _ ≤ msh (n / 4) := by linarith [msh_pos (n / 4)]

theorem num_quarter (n : ℕ) : (n : ℝ) / 4 - 1 ≤ ((n / 4 : ℕ) : ℝ) := by
  have h1 : n ≤ 4 * (n / 4) + 4 := by omega
  have h2 : (n : ℝ) ≤ 4 * ((n / 4 : ℕ) : ℝ) + 4 := by exact_mod_cast h1
  linarith

theorem num_tube {n : ℕ} (hn : 48 ≤ n) {ε : ℝ} (hε : ε ≤ n / 16) : 20 * msh (n / 4) ≤ Real.exp (-ε) := by
  have h1 := num_quarter n
  have hn' : (48 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (20 : ℝ) ≤ Real.exp 3 := by
    have h3 := Real.exp_one_gt_d9
    have h4 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h4]
    calc (20 : ℝ) ≤ 2.7182818283 ^ 3 := by norm_num
      _ ≤ _ := by gcongr
  have h3 : msh (n / 4) = Real.exp (-(((n / 4 : ℕ) : ℝ) * Real.log 2)) := by rw [msh, ← Real.exp_log (show (0 : ℝ) < 2⁻¹ by norm_num), ← Real.exp_nat_mul, Real.log_inv]; congr 1; ring
  have h4 := Real.log_two_gt_d9
  have h5 : ((n : ℝ) / 4 - 1) * 0.69 ≤ ((n / 4 : ℕ) : ℝ) * Real.log 2 := mul_le_mul h1 (by linarith) (by norm_num) (Nat.cast_nonneg _)
  calc 20 * msh (n / 4) ≤ Real.exp 3 * msh (n / 4) := by gcongr; exact (msh_pos _).le
    _ = Real.exp (3 - ((n / 4 : ℕ) : ℝ) * Real.log 2) := by rw [h3, ← Real.exp_add]; congr 1
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- the cost at the end points -/
theorem num_cost {C K s b H c₁ c₀ δ : ℝ} {n : ℕ} (hC : 0 < C) (hK : 1 + Real.log (3 * C) ≤ K) (hs : 0 ≤ s) (hsb : s ≤ b) (hH : 0 ≤ H) (hH' : H ≤ c₀ * δ * n) (hc₁ : 0 < c₁) (hc₁' : c₁ ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hc₀ : (b + 4) * (4 * c₀) ≤ c₁) (hKε : K ≤ c₀ * δ * n) : C * Real.exp (s * H - c₁ * δ * ((n / 4 : ℕ) : ℝ)) ≤ Real.exp (-(c₀ * δ * n)) * (Real.exp (-(2 * (c₀ * δ * n))) / 3) := by
  have h1 := num_quarter n
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 : c₁ * δ * (n / 4 - 1) ≤ c₁ * δ * ((n / 4 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : s * H ≤ b * (c₀ * δ * n) := mul_le_mul hsb hH' hH (hs.trans hsb)
  have h4 : (b + 4) * (4 * c₀) * (δ * n) ≤ c₁ * (δ * n) := mul_le_mul_of_nonneg_right hc₀ (by positivity)
  have h5 : c₁ * δ ≤ 1 := by nlinarith
  have h6 : C = Real.exp (Real.log (3 * C)) / 3 := by rw [Real.exp_log (by positivity)]; ring
  have h7 : Real.log (3 * C) + (s * H - c₁ * δ * ((n / 4 : ℕ) : ℝ)) ≤ -(c₀ * δ * n) + -(2 * (c₀ * δ * n)) := by nlinarith
  calc C * Real.exp (s * H - c₁ * δ * ((n / 4 : ℕ) : ℝ)) = Real.exp (Real.log (3 * C) + (s * H - c₁ * δ * ((n / 4 : ℕ) : ℝ))) / 3 := by rw [Real.exp_add]; nth_rewrite 1 [h6]; ring
    _ ≤ Real.exp (-(c₀ * δ * n) + -(2 * (c₀ * δ * n))) / 3 := by gcongr
    _ = _ := by rw [Real.exp_add]; ring

/-- the lower bound for exits -/
theorem num_low {A b₁ x M ε : ℝ} {n : ℕ} (hA : 2 ≤ A) (hb₁ : 0 < b₁) (hx : A⁻¹ ^ (2 * n) ≤ x) (hM : M ≤ n) (hε : ε ≤ n) :
    Real.exp (ε - (2 * b₁ * Real.log A + 2) * n) ≤ Real.exp (-M) * min x 1 ^ b₁ := by
  have hA0 : 0 < A := by linarith
  have h1 : A⁻¹ ^ (2 * n) ≤ min x 1 := le_min hx (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith)))
  have h2 : Real.exp (-(2 * b₁ * Real.log A * n)) ≤ min x 1 ^ b₁ := by
    refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (by positivity) h1 hb₁.le)
    rw [Real.rpow_def_of_pos (by positivity), Real.log_pow, Real.log_inv]; congr 1; push_cast; ring
  calc Real.exp (ε - (2 * b₁ * Real.log A + 2) * n) ≤ Real.exp (-M + -(2 * b₁ * Real.log A * n)) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (-M) * Real.exp (-(2 * b₁ * Real.log A * n)) := Real.exp_add _ _
    _ ≤ _ := by gcongr

end ChargeContinuity.P2
