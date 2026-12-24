import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# `StP7`: the numbers of the two final steps
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace ChargeContinuity.P7

/-- the two steps put together -/
theorem fin_num {r a a' e₁ e₂ e : ℝ} (hr : 0 ≤ r) (he1 : 0 ≤ e₁) (he2 : 0 ≤ e₂) (h1 : r * a ≤ a') (h2 : r * e₁ + e₂ ≤ e) (X : ℝ≥0∞) :
    ENNReal.ofReal r * (ENNReal.ofReal a * X + ENNReal.ofReal e₁) + ENNReal.ofReal e₂ ≤ ENNReal.ofReal a' * X + ENNReal.ofReal e := by
  rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hr, ← ENNReal.ofReal_mul hr, add_assoc, ← ENNReal.ofReal_add (by positivity) he2]
  gcongr

/-- `2e^{-τm} + e^{-c'δm} ≤ e^{-cδm}` -/
theorem err_num {r τ c c' δ m : ℝ} (hr : r ≤ 2) (hc : 0 < c) (h1 : 2 * c ≤ τ) (h2 : 2 * c ≤ c') (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hm : 0 < m) (hlarge : 2 ≤ c * δ * m) :
    r * Real.exp (-(τ * m)) + Real.exp (-(c' * δ * m)) ≤ Real.exp (-(c * δ * m)) := by
  have hδm : 0 < δ * m := by positivity
  have e1 : Real.exp (-(τ * m)) ≤ Real.exp (-(c * δ * m) + -(c * δ * m)) := Real.exp_le_exp.2 (by
    have h3 : 2 * c * (δ * m) ≤ τ * m := by
      calc 2 * c * (δ * m) ≤ 2 * c * (1 * m) := by gcongr
        _ ≤ τ * m := by rw [one_mul]; gcongr
    linarith)
  have e2 : Real.exp (-(c' * δ * m)) ≤ Real.exp (-(c * δ * m) + -(c * δ * m)) := Real.exp_le_exp.2 (by
    have h3 : 2 * c * (δ * m) ≤ c' * (δ * m) := by gcongr
    linarith)
  have e3 : Real.exp (-(c * δ * m)) * 3 ≤ 1 := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (c * δ * m)]
  rw [Real.exp_add] at e1 e2
  have h0 := Real.exp_pos (-(c * δ * m))
  have h4 := Real.exp_pos (-(τ * m))
  nlinarith [mul_le_mul_of_nonneg_right hr h4.le]

/-- the factor `1 + C/m` is absorbed if `m ≥ 2(C₀+1)C/ε` -/
theorem coeff_num {C C₀ Q b ε m : ℝ} (hC : 0 ≤ C) (hC₀ : 1 ≤ C₀) (hb : 1 ≤ b) (hbC : b ≤ C₀) (hε : 0 < ε) (hε4 : ε < 1 / 4) (hm : 0 < m) (hQ : 2 * (C₀ + 1) * C ≤ Q) (hmQ : Q * (1 / ε) ≤ m) :
    0 ≤ 1 + C / m ∧ 1 + C / m ≤ 2 ∧ (1 + C / m) * (b + ε / 2) ≤ b + ε := by
  have h0 : 0 ≤ C / m := by positivity
  have h1 : C / m * (2 * (C₀ + 1)) ≤ ε := by
    have h5 : Q * (1 / ε) * ε = Q := by field_simp
    have h6 := mul_le_mul_of_nonneg_right hmQ hε.le
    rw [div_mul_eq_mul_div, div_le_iff₀ hm]; linarith
  have h2 := mul_le_mul_of_nonneg_left (show b + ε / 2 ≤ C₀ + 1 by linarith) h0
  have h3 := mul_le_mul_of_nonneg_left hC₀ h0
  refine ⟨by linarith, by linarith, by linarith⟩

end ChargeContinuity.P7
