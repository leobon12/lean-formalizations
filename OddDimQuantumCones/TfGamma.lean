import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The modulus of `Γ` on the vertical lines through `1` and `m + 1/2`

Used in the proof of Corollary 4.3, that is (2.5).
-/

set_option autoImplicit false

noncomputable section

open Complex Finset
open scoped ComplexConjugate

namespace OddDimQuantumCones.Tf

/-- `|Γ(1 + ix)|² = πx / sinh(πx)` for `x ≠ 0`. -/
theorem normSq_Gamma_one_add {x : ℝ} (hx : x ≠ 0) :
    normSq (Gamma (1 + x * I)) = Real.pi * x / Real.sinh (Real.pi * x) := by
  have hxI : (x : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hx) I_ne_zero
  have hs : (Real.sinh (Real.pi * x) : ℂ) ≠ 0 := by
    rw [ofReal_ne_zero, ← Real.sinh_zero]
    exact fun h => mul_ne_zero Real.pi_ne_zero hx (Real.sinh_injective h)
  apply ofReal_injective
  have hc : conj (1 + (x : ℂ) * I) = 1 - x * I := by simp [sub_eq_add_neg]
  have hsin : sin ((Real.pi : ℂ) * (x * I)) = (Real.sinh (Real.pi * x) : ℂ) * I := by
    rw [← mul_assoc, sin_mul_I]
    push_cast
    rfl
  rw [← mul_conj, ← Gamma_conj, hc, add_comm (1 : ℂ), Gamma_add_one _ hxI, mul_assoc,
    Gamma_mul_Gamma_one_sub, hsin]
  rw [ofReal_div, ofReal_mul]
  field_simp

/-- `|Γ(1/2 + ix)|² = π / cosh(πx)`. -/
theorem normSq_Gamma_half_add (x : ℝ) :
    normSq (Gamma (1 / 2 + x * I)) = Real.pi / Real.cosh (Real.pi * x) := by
  apply ofReal_injective
  have hc : conj (1 / 2 + (x : ℂ) * I) = 1 - (1 / 2 + x * I) := by
    simp only [map_add, map_mul, conj_ofReal, conj_I, map_div₀, map_one, map_ofNat]
    ring
  have hsin : sin ((Real.pi : ℂ) * (1 / 2 + x * I)) = (Real.cosh (Real.pi * x) : ℂ) := by
    rw [show (Real.pi : ℂ) * (1 / 2 + x * I) = (Real.pi * x : ℂ) * I + Real.pi / 2 by ring,
      sin_add_pi_div_two, cos_mul_I]
    push_cast
    rfl
  rw [← mul_conj, ← Gamma_conj, hc, Gamma_mul_Gamma_one_sub, hsin, ofReal_div]

/-- `|Γ(m + 1/2 + ix)|² = ∏_{j<m} ((j + 1/2)² + x²) · |Γ(1/2 + ix)|²`. -/
theorem normSq_Gamma_nat_add_half_add (m : ℕ) (x : ℝ) :
    normSq (Gamma (m + 1 / 2 + x * I)) =
      (∏ j ∈ range m, (((j : ℝ) + 1 / 2) ^ 2 + x ^ 2)) * normSq (Gamma (1 / 2 + x * I)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hz : (m : ℂ) + 1 / 2 + x * I = ((m + 1 / 2 : ℝ) : ℂ) + (x : ℂ) * I := by push_cast; ring
    have hN : normSq ((m : ℂ) + 1 / 2 + x * I) = ((m : ℝ) + 1 / 2) ^ 2 + x ^ 2 := by
      rw [hz, normSq_add_mul_I]
    have hne : (m : ℂ) + 1 / 2 + x * I ≠ 0 := by
      rw [← normSq_pos, hN]
      positivity
    rw [show ((m + 1 : ℕ) : ℂ) + 1 / 2 + x * I = (m + 1 / 2 + x * I) + 1 by push_cast; ring,
      Gamma_add_one _ hne, normSq_mul, ih, prod_range_succ, hN]
    ring

end OddDimQuantumCones.Tf
