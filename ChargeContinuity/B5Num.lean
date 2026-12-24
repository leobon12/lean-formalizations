import ChargeContinuity.A1

/-!
# `StB5`, part 6: the threshold `Φ`

`thresh`: for `M₀ > 0` there is `Φ` in the growth class, a power of fifth degree, with `M₀ (k+1)⁴ ≤ e^{εk/2}` and `k ≥ 1` for all `k ≥ Φ(1/ε)`, `0 < ε ≤ 1`.
-/

set_option autoImplicit false

namespace ChargeContinuity.B5

theorem thresh {M₀ : ℝ} (hM : 0 < M₀) : ∃ Φ : ℝ → ℝ, A1.InT Φ ∧ ∀ (ε : ℝ) (k : ℕ), 0 < ε → ε ≤ 1 → Φ (1 / ε) ≤ k → M₀ * ((k : ℝ) + 1) ^ 4 ≤ Real.exp (ε * k / 2) := by
  have hc : 1 ≤ 61440 * M₀ + 1 := by linarith
  refine ⟨fun x => (61440 * M₀ + 1) * (x * (x * (x * (x * x)))), (A1.InT.id.mul (A1.InT.id.mul (A1.InT.id.mul (A1.InT.id.mul A1.InT.id)))).const_mul hc, fun ε k h0 h1 hk => ?_⟩
  have h2 : (61440 * M₀ + 1) ≤ ε ^ 5 * k := by
    have h3 := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ ε ^ 5)
    refine le_trans (le_of_eq ?_) h3
    field_simp
  have hk0 := Nat.cast_nonneg (α := ℝ) k
  have h4 : ε ^ 5 ≤ 1 := pow_le_one₀ h0.le h1
  have hk1 : (1 : ℝ) ≤ k := by nlinarith
  have h5 : ((k : ℝ) + 1) ^ 4 ≤ (2 * k) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
  have h6 : (ε * k / 2) ^ 5 / (Nat.factorial 5 : ℕ) ≤ Real.exp (ε * k / 2) := Real.pow_div_factorial_le_exp _ (by positivity) 5
  refine le_trans ?_ h6
  have h7 : (ε * k / 2) ^ 5 / ((Nat.factorial 5 : ℕ) : ℝ) = (ε ^ 5 * k) * (k : ℝ) ^ 4 / 3840 := by norm_num [Nat.factorial]; ring
  rw [h7]
  have h8 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (k : ℝ) ^ 4)
  have h9 := mul_le_mul_of_nonneg_left h5 hM.le
  have h10 : 0 ≤ (k : ℝ) ^ 4 := by positivity
  have h11 : M₀ * (2 * (k : ℝ)) ^ 4 = 16 * (M₀ * k ^ 4) := by ring
  rw [h11] at h9
  linarith

end ChargeContinuity.B5
