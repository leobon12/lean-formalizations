import ThickPoints.StatementBCheckNoise
import Mathlib.Analysis.Asymptotics.Theta

/-!
# Checks: the conventions of Theorem 10.1 agree, and "in particular" follows

All of these are deterministic; the theorems enter as hypotheses.

* `exponent_convention`: for positive numbers `m_n` (median distances) and `a_n = -ξ^{-1} log(2^n m_n)` (medians of `J_n`), `(1/n) log₂ m_n → -1 + ξQ` if and only if `a_n/t_n → -Q`. So `Q̃_d(ξ) = -a^ξ`, and `distance_exponents` and `lfppExponent_spec` say the same thing about the medians.
* `log_convention`: the same for `log m_n / t_n`, the form of (10.2). `zero_charge`: at `β = 0` the right side of (10.2) is `-1 + ξ max{Q̃, 0}`.
* `second_formula_of_bounds`: (10.1) implies `α_c(d) = -lim Q̃_d(ξ)`.
* `order_of_bounds`: `c √d ≤ α_c(d) ≤ √(2(d-1))` for large `d` gives "order `√d`".
* `slopes_agree`: for `ℓ(x) = ℓ(y) = 0` the right side of (9.1) is `min{a, β}`, the one of (9.2).
-/

set_option autoImplicit false
noncomputable section
open Filter Topology Set Asymptotics

namespace ThickPoints.ST2

variable {d : ℕ}

theorem bandTime_pos {n : ℕ} (hn : 0 < n) : 0 < bandTime n := mul_pos (Nat.cast_pos.2 hn) (Real.log_pos one_lt_two)

theorem logb_div_eq {n : ℕ} (m : ℝ) : Real.logb 2 m / n = Real.log m / bandTime n := by
  rw [Real.logb, bandTime, div_div, mul_comm]

theorem log_convention (m : ℕ → ℝ) (c : ℝ) : Tendsto (fun n : ℕ => Real.logb 2 (m n) / n) atTop (𝓝 c) ↔ Tendsto (fun n : ℕ => Real.log (m n) / bandTime n) atTop (𝓝 c) := by
  simp only [logb_div_eq]

theorem exponent_convention {ξ : ℝ} (hξ : 0 < ξ) {m : ℕ → ℝ} (hm : ∀ n, 0 < m n) (Q : ℝ) :
    Tendsto (fun n : ℕ => Real.logb 2 (m n) / n) atTop (𝓝 (-1 + ξ * Q)) ↔ Tendsto (fun n : ℕ => -ξ⁻¹ * Real.log (2 ^ n * m n) / bandTime n) atTop (𝓝 (-Q)) := by
  rw [log_convention]
  have h : ∀ᶠ n : ℕ in atTop, -ξ⁻¹ * Real.log (2 ^ n * m n) / bandTime n = -ξ⁻¹ * (1 + Real.log (m n) / bandTime n) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h1 := (bandTime_pos hn).ne'
    rw [Real.log_mul (by positivity) (hm n).ne', Real.log_pow, mul_div_assoc, add_div]
    change _ * (bandTime n / bandTime n + _) = _
    rw [div_self h1]
  rw [tendsto_congr' h]
  constructor
  · intro h1
    have h2 := (h1.const_add 1).const_mul (-ξ⁻¹)
    have e : -ξ⁻¹ * (1 + (-1 + ξ * Q)) = -Q := by field_simp; ring
    rwa [e] at h2
  · intro h1
    have h2 := (h1.const_mul (-ξ)).const_add (-1)
    have e : -1 + -ξ * -Q = -1 + ξ * Q := by ring
    rw [e] at h2
    refine h2.congr fun n => ?_
    field_simp; ring

theorem zero_charge {ξ : ℝ} (Q : ℝ) : -1 - ξ * min (-Q) 0 = -1 + ξ * max Q 0 := by
  have h : min (-Q) 0 = -max Q 0 := by
    have := min_neg_neg Q 0
    rwa [neg_zero] at this
  rw [h]; ring

theorem second_formula_of_bounds {α : ℝ} {Q : ℝ → ℝ} (h : ∀ ξ, 0 < ξ → 0 ≤ α + Q ξ ∧ α + Q ξ ≤ d / ξ) : Tendsto (fun ξ => -Q ξ) atTop (𝓝 α) := by
  have h1 : Tendsto (fun ξ : ℝ => α - d / ξ) atTop (𝓝 α) := by simpa using (tendsto_const_nhds (x := α)).sub (tendsto_const_nhds (x := (d : ℝ)).div_atTop tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with ξ hξ
    linarith [(h ξ hξ).2]
  · filter_upwards [eventually_gt_atTop 0] with ξ hξ
    linarith [(h ξ hξ).1]

theorem order_of_bounds {c : ℝ} (hc : 0 < c) (h : ∀ᶠ d : ℕ in atTop, c * √d ≤ alphaC d ∧ alphaC d ≤ √(2 * ((d : ℝ) - 1))) : alphaC =Θ[atTop] fun d : ℕ => √d := by
  refine ⟨IsBigO.of_bound √2 ?_, IsBigO.of_bound c⁻¹ ?_⟩
  · filter_upwards [h] with d hd
    have h0 : 0 ≤ alphaC d := (by positivity : (0 : ℝ) ≤ c * √d).trans hd.1
    rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_mul zero_le_two]
    exact hd.2.trans (Real.sqrt_le_sqrt (by linarith))
  · filter_upwards [h] with d hd
    have h0 : 0 ≤ alphaC d := (by positivity : (0 : ℝ) ≤ c * √d).trans hd.1
    rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
    exact hd.1

theorem slopes_agree (a β : ℝ) : min (a : EReal) (min ((0 : EReal) + β) ((0 : EReal) + β)) = ((min a β : ℝ) : EReal) := by
  rw [min_self, zero_add, EReal.coe_strictMono.monotone.map_min]

end ThickPoints.ST2
