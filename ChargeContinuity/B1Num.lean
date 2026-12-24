import Mathlib

/-!
# `StB1`, part 1: the numbers

* `exists_level`: for every `u ≥ 1` there is a level `k ≥ k₀` with `B(k+1) ≤ u`, for which the two error terms of the level `k` are below `C exp(-c u²/log(2+u))`; or this bound is at least `1`. The level is `2^k ≍ (u+2)²`.
-/

set_option autoImplicit false
noncomputable section
open Real Filter

namespace ChargeContinuity.B1

/-- `log(2+u) ≤ ε(2+u)` for large `u` -/
theorem exists_log_le {ε : ℝ} (hε : 0 < ε) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u → log (2 + u) ≤ ε * u := by
  have h1 : ∀ᶠ x : ℝ in atTop, ‖log x‖ ≤ ε / 3 * ‖x‖ := isLittleO_log_id_atTop.bound (by positivity)
  obtain ⟨a, ha⟩ := eventually_atTop.1 h1
  refine ⟨max 1 a, le_max_left _ _, fun u hu => ?_⟩
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have h2 := ha (2 + u) (by linarith [(le_max_right 1 a).trans hu])
  rw [norm_eq_abs, norm_eq_abs, abs_of_pos (by linarith : 0 < 2 + u)] at h2
  have h3 := le_abs_self (log (2 + u))
  have h4 : ε / 3 * (2 + u) ≤ ε * u := by nlinarith
  linarith

theorem exists_level (k₀ : ℕ) {B c₁ C₁ : ℝ} (hB : 0 < B) (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ u : ℝ, 1 ≤ u →
    (∃ k : ℕ, k₀ ≤ k ∧ B * (k + 1) ≤ u ∧ C₁ * exp (C₁ * k) * exp (-c₁ * 2 ^ k) + C₁ * exp (-c₁ * u ^ 2 / (k + 1)) ≤ C * exp (-c * u ^ 2 / log (2 + u))) ∨
      1 ≤ C * exp (-c * u ^ 2 / log (2 + u)) := by
  have hl2 : 1 / 2 < log 2 := by have := log_two_gt_d9; linarith
  set A : ℝ := 4 + k₀ + 2 with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨u₀, hu₀, hlog⟩ := exists_log_le (ε := min (1 / (B * A)) (c₁ / (2 * (C₁ * A)))) (by positivity)
  set c : ℝ := min (c₁ / 2) (c₁ / A) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c, 2 * C₁ + exp (c * u₀ ^ 2), hc0, by positivity, fun u hu => ?_⟩
  have hlu : 1 ≤ log (2 + u) := by
    rw [le_log_iff_exp_le (by linarith)]
    have := exp_one_lt_d9; linarith
  set l : ℝ := log (2 + u) with hl
  have hl0 : 0 < l := by linarith
  rcases le_or_gt u u₀ with h | h
  · right
    have h1 : c * u ^ 2 / l ≤ c * u₀ ^ 2 := (div_le_self (by positivity) hlu).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h 2) hc0.le)
    calc (1 : ℝ) = exp (c * u₀ ^ 2) * exp (-(c * u₀ ^ 2)) := by rw [← exp_add, add_neg_cancel, exp_zero]
      _ ≤ _ := mul_le_mul (by linarith) (exp_le_exp.2 (by rw [neg_mul, neg_div]; linarith)) (exp_pos _).le (by positivity)
  left
  have hll := hlog u h.le
  have hl1 : B * (A * l) ≤ u := by
    have h1 : l ≤ 1 / (B * A) * u := hll.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith))
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hB hA0).le
    have e : B * A * (1 / (B * A) * u) = u := by field_simp
    rw [e] at h2; linarith
  have hl2' : C₁ * (A * l) ≤ c₁ / 2 * u := by
    have h1 : l ≤ c₁ / (2 * (C₁ * A)) * u := hll.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith))
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hC₁ hA0).le
    have e : C₁ * A * (c₁ / (2 * (C₁ * A)) * u) = c₁ / 2 * u := by field_simp
    rw [e] at h2; linarith
  set y : ℝ := 2 * l / log 2 with hy
  have hy0 : 0 ≤ y := by positivity
  set k : ℕ := ⌈y⌉₊ + k₀ with hk
  have hky : y ≤ ⌈y⌉₊ := Nat.le_ceil y
  have hky' : (⌈y⌉₊ : ℝ) < y + 1 := Nat.ceil_lt_add_one hy0
  have hyl : y ≤ 4 * l := by rw [hy, div_le_iff₀ (by linarith)]; nlinarith
  have hkA : (k : ℝ) + 1 ≤ A * l := by
    rw [hk, hA]; push_cast
    have : (k₀ : ℝ) + 2 ≤ (k₀ + 2) * l := le_mul_of_one_le_right (by positivity) hlu
    nlinarith
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have h2k : u ^ 2 ≤ (2 : ℝ) ^ k := by
    have h1 : (2 + u) ^ 2 ≤ (2 : ℝ) ^ ⌈y⌉₊ := by
      rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow]
      have := (div_le_iff₀ (by linarith)).1 (hy ▸ hky)
      push_cast; linarith
    have h2 : (2 : ℝ) ^ ⌈y⌉₊ ≤ 2 ^ k := pow_le_pow_right₀ one_le_two (by omega)
    nlinarith
  refine ⟨k, by omega, (mul_le_mul_of_nonneg_left hkA hB.le).trans hl1, ?_⟩
  have e0 : -c * u ^ 2 / l = -(c * u ^ 2 / l) := by ring
  have t1 : C₁ * exp (C₁ * k) * exp (-c₁ * 2 ^ k) ≤ C₁ * exp (-c * u ^ 2 / l) := by
    rw [mul_assoc, ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hC₁.le
    have h1 : C₁ * k ≤ C₁ * (A * l) := mul_le_mul_of_nonneg_left (by linarith) hC₁.le
    have h2 : c₁ * u ^ 2 ≤ c₁ * 2 ^ k := mul_le_mul_of_nonneg_left h2k hc₁.le
    have h3 : c * u ^ 2 / l ≤ c₁ / 2 * u ^ 2 := (div_le_self (by positivity) hlu).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg u))
    have h4 : c₁ / 2 * u ≤ c₁ / 2 * u ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    rw [e0]; linarith
  have t2 : C₁ * exp (-c₁ * u ^ 2 / (k + 1)) ≤ C₁ * exp (-c * u ^ 2 / l) := by
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hC₁.le
    have h1 : c₁ * u ^ 2 / (A * l) ≤ c₁ * u ^ 2 / (k + 1) := div_le_div_of_nonneg_left (by positivity) (by positivity) hkA
    have h2 : c * u ^ 2 / l ≤ c₁ / A * u ^ 2 / l := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg u)) hl0.le
    have h3 : c₁ / A * u ^ 2 / l = c₁ * u ^ 2 / (A * l) := by field_simp
    have e1 : -c₁ * u ^ 2 / ((k : ℝ) + 1) = -(c₁ * u ^ 2 / (k + 1)) := by ring
    rw [e0, e1]; linarith
  have h5 : 0 ≤ exp (c * u₀ ^ 2) * exp (-c * u ^ 2 / l) := by positivity
  rw [add_mul]; linarith

end ChargeContinuity.B1
