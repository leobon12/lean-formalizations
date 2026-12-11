import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The summability arithmetic in Remark 3.4

SV-03.13, paper Remark 3.4, text lines 849–853 (PDF p. 16). This proves
precisely the stated sufficient range of the direct surface-maximum method.
-/

set_option autoImplicit false
noncomputable section
open Filter

namespace PositiveQMetric

/-- Every fixed polynomial factor is dominated by the strictly decaying geometric factor. -/
theorem summable_surface_connection {ξ Q a k : ℝ} (hξ : 0 < ξ) (ha : a < Q)
    (hk : 0 ≤ k) :
    Summable (fun m : ℕ => (1 + (m : ℝ)) ^ k *
      (2 : ℝ) ^ (-ξ * (Q - a) * (m : ℝ))) := by
  let j : ℕ := ⌈k⌉₊
  have hkj : k ≤ (j : ℝ) := Nat.le_ceil k
  let r : ℝ := (2 : ℝ) ^ (-ξ * (Q - a))
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hr0]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith)
  have hs : Summable (fun m : ℕ => ((m : ℝ) + 1) ^ j * r ^ m) := by
    have h := (summable_pow_mul_geometric_of_norm_lt_one j hr).comp_injective
      (fun a b h => Nat.succ_injective h)
    have h' := h.mul_right r⁻¹
    simpa only [Function.comp_apply, Nat.cast_succ, pow_succ, mul_assoc,
      mul_inv_cancel₀ hr0.ne', mul_one] using h'
  apply hs.of_nonneg_of_le
  · intro m
    positivity
  · intro m
    rw [show (2 : ℝ) ^ (-ξ * (Q - a) * (m : ℝ)) = r ^ m by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr0.le _)
    rw [← Real.rpow_natCast]
    simpa only [add_comm (1 : ℝ)] using
      Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (Nat.cast_nonneg m) : (1 : ℝ) ≤ 1 + (m : ℝ)) hkj

/-- The parameter required in Remark 3.4 exists throughout its stated strict range. -/
theorem exists_summable_surface_slope (d : ℕ) {ξ Q : ℝ} (hξ : 0 < ξ)
    (hQ : Real.sqrt (2 * ((d : ℝ) - 1)) < Q) :
    ∃ a : ℝ, Real.sqrt (2 * ((d : ℝ) - 1)) < a ∧ a < Q ∧
      ∀ k : ℝ, 0 ≤ k → Summable (fun m : ℕ => (1 + (m : ℝ)) ^ k *
        (2 : ℝ) ^ (-ξ * (Q - a) * (m : ℝ))) := by
  obtain ⟨a, hsa, haQ⟩ := exists_between hQ
  exact ⟨a, hsa, haQ, fun k hk => summable_surface_connection hξ haQ hk⟩

#print axioms summable_surface_connection
#print axioms exists_summable_surface_slope

end PositiveQMetric
