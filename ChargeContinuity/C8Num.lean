import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# `StC8`, part 9: the numbers, `λ = e^{D m}√S`, `D = C₂/2 + 1`
-/

set_option autoImplicit false

namespace ChargeContinuity.C8

/-- `λm ≤ S` as soon as `S ≥ (m e^{Dm})²` -/
theorem lam_mul_le {D S m : ℝ} (hS : (m * Real.exp (D * m)) ^ 2 ≤ S) : Real.exp (D * m) * √S * m ≤ S := by
  have h0 : 0 ≤ S := (sq_nonneg _).trans hS
  have h1 : m * Real.exp (D * m) ≤ √S := Real.le_sqrt_of_sq_le hS
  calc Real.exp (D * m) * √S * m = m * Real.exp (D * m) * √S := by ring
    _ ≤ √S * √S := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
    _ = S := Real.mul_self_sqrt h0

theorem num_bound {C₁ C₂ CE A ε S m p : ℝ} (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂) (hE : 0 ≤ CE) (hA : 0 ≤ A) (hm : 1 ≤ m) (hS : 1 ≤ S) (hp : Real.exp (-(C₂ * m)) ≤ p) :
    Real.exp ((C₂ / 2 + 1) * m) * √S * ε * m + C₁ + A * (Real.exp ((C₂ / 2 + 1) * m) * √S) * √(Real.log (Real.exp 1 / p)) + √(CE * (S + 1) / p) ≤
      Real.exp ((C₂ / 2 + 1) * m) * √S * m * (ε + (C₁ + A * √(1 + C₂) + √(2 * CE)) / √m) := by
  have hp0 : 0 < p := (Real.exp_pos _).trans_le hp
  have hm0 : 0 < m := by linarith
  have hs : 0 < √m := Real.sqrt_pos.2 hm0
  have hsm : √m * √m = m := Real.mul_self_sqrt hm0.le
  have hs1 : 1 ≤ √m := Real.one_le_sqrt.2 hm
  set l := Real.exp ((C₂ / 2 + 1) * m) * √S with hl
  have hl1 : 1 ≤ l := one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) (Real.one_le_sqrt.2 hS)
  have hl0 : 0 ≤ l := by linarith
  have e : l * m * (ε + (C₁ + A * √(1 + C₂) + √(2 * CE)) / √m) = l * ε * m + (C₁ * (l * √m) + A * l * (√(1 + C₂) * √m) + √(2 * CE) * (l * √m)) := by
    have : m / √m = √m := by rw [div_eq_iff hs.ne', hsm]
    calc _ = l * ε * m + l * (C₁ + A * √(1 + C₂) + √(2 * CE)) * (m / √m) := by ring
      _ = _ := by rw [this]; ring
  have t1 : C₁ ≤ C₁ * (l * √m) := le_mul_of_one_le_right h1 (one_le_mul_of_one_le_of_one_le hl1 hs1)
  have t2 : √(Real.log (Real.exp 1 / p)) ≤ √(1 + C₂) * √m := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    rw [Real.log_div (Real.exp_pos _).ne' hp0.ne', Real.log_exp]
    have := (Real.le_log_iff_exp_le hp0).2 hp
    nlinarith
  have t3 : √(CE * (S + 1) / p) ≤ √(2 * CE) * (l * √m) := by
    have h3 : CE * (S + 1) / p ≤ 2 * CE * (S * Real.exp (C₂ * m)) := by
      rw [div_le_iff₀ hp0]
      have h4 : 1 ≤ Real.exp (C₂ * m) * p := by
        have := mul_le_mul_of_nonneg_left hp (Real.exp_pos (C₂ * m)).le
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      calc CE * (S + 1) ≤ 2 * CE * S * 1 := by nlinarith
        _ ≤ 2 * CE * S * (Real.exp (C₂ * m) * p) := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = _ := by ring
    refine (Real.sqrt_le_sqrt h3).trans ?_
    rw [Real.sqrt_mul (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    refine le_trans ?_ (le_mul_of_one_le_right hl0 hs1)
    rw [Real.sqrt_mul (by positivity), mul_comm, hl]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [← Real.exp_half]
    exact Real.exp_le_exp.2 (by nlinarith)
  have t4 := mul_le_mul_of_nonneg_left t2 (mul_nonneg hA hl0)
  rw [e]; linarith

end ChargeContinuity.C8
