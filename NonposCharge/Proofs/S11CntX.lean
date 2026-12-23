import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Basic.Real.Basic

/-!
# Proposition 11.17 (`prop:count`), Step 6: the arithmetic for one type
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped Nat

namespace NonposCharge.Proofs.Cnt

/-- `n = ⌈N⌉` elements, `N = τ₀ / (R u)`, and the bound from the counting argument. -/
theorem num_type {n k n₁ : ℕ} {x S CV u R τ₀ : ℝ} (hx : (n.choose k : ℝ) * x ≤ S * (CV / u) ^ (k - n₁)) (hx0 : 0 ≤ x) (hS : 0 ≤ S) (hCV : 1 ≤ CV) (hu : 0 < u) (hR : 0 < R) (hτ : 0 < τ₀)
    (hn : τ₀ / (R * u) ≤ n) (hk : (2 * k : ℝ) ≤ τ₀ / (R * u)) (hn₁ : n₁ ≤ k) : x ≤ S * CV ^ k * k ! * 2 ^ k * R ^ k * τ₀⁻¹ ^ k * u ^ n₁ := by
  have hN : 0 < τ₀ / (R * u) := by positivity
  have h1 : (τ₀ / (R * u) / 2) ^ k / k ! ≤ (n.choose k : ℝ) := by
    refine le_trans ?_ (Nat.pow_le_choose (α := ℝ) k n)
    have h2 : (2 * k : ℝ) ≤ n := hk.trans hn
    have h3 : 2 * k ≤ n := by exact_mod_cast h2
    gcongr
    have h4 : ((n + 1 - k : ℕ) : ℝ) = n + 1 - k := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [h4]; linarith
  have h5 : (CV / u) ^ (k - n₁) ≤ CV ^ k * (u⁻¹ ^ k * u ^ n₁) := by
    have e : u⁻¹ ^ (k - n₁) = u⁻¹ ^ k * u ^ n₁ := by
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hn₁
      rw [Nat.add_sub_cancel_left, pow_add, inv_pow, inv_pow]; field_simp
    rw [div_eq_mul_inv, mul_pow, e]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hCV (Nat.sub_le _ _)) (by positivity)
  have h6 : (τ₀ / (R * u) / 2) ^ k / k ! * x ≤ S * (CV ^ k * (u⁻¹ ^ k * u ^ n₁)) :=
    (mul_le_mul_of_nonneg_right h1 hx0).trans (hx.trans (mul_le_mul_of_nonneg_left h5 hS))
  have h7 : 0 < (τ₀ / (R * u) / 2) ^ k / k ! := by positivity
  rw [← le_div_iff₀' h7] at h6
  refine h6.trans (le_of_eq ?_)
  simp only [div_pow, mul_pow, inv_pow]
  field_simp

/-- The powers of two. -/
theorem num_pow {k n₁ m : ℕ} {u b₂ θ κ g C : ℝ} (hb₂ : b₂ ∈ Ioo (0 : ℝ) 1) (hu : 0 < u) (hu2 : u ≤ b₂⁻¹ * (2 : ℝ) ^ (-(θ * m))) (hu1 : b₂⁻¹ * (2 : ℝ) ^ (-(θ * m)) ≤ 1) (hn₁ : κ * k ≤ n₁) (hκ1 : κ ≤ 1)
    (hC : 0 ≤ C) (hg : g ≤ 1 / 2 * κ * θ * k) : C * ((2 : ℝ) ^ (-(1 / 2 * κ * θ * m)))⁻¹ ^ k * u ^ n₁ ≤ C * b₂⁻¹ ^ k * (2 : ℝ) ^ (-(g * m)) := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(θ * m)) := Real.rpow_pos_of_pos two_pos _
  have hb0 := hb₂.1
  have hb : 1 ≤ b₂⁻¹ := (one_le_inv₀ hb0).2 hb₂.2.le
  have h1 : u ^ n₁ ≤ b₂⁻¹ ^ k * (2 : ℝ) ^ (-(θ * m) * (κ * k)) := by
    calc u ^ n₁ ≤ (b₂⁻¹ * (2 : ℝ) ^ (-(θ * m))) ^ n₁ := pow_le_pow_left₀ hu.le hu2 _
      _ = (b₂⁻¹ * (2 : ℝ) ^ (-(θ * m))) ^ (n₁ : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (b₂⁻¹ * (2 : ℝ) ^ (-(θ * m))) ^ (κ * k) := Real.rpow_le_rpow_of_exponent_ge (by positivity) hu1 hn₁
      _ = b₂⁻¹ ^ (κ * k) * (2 : ℝ) ^ (-(θ * m) * (κ * k)) := by rw [Real.mul_rpow (by positivity) h2.le, ← Real.rpow_mul two_pos.le]
      _ ≤ b₂⁻¹ ^ (k : ℝ) * (2 : ℝ) ^ (-(θ * m) * (κ * k)) := by
          refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hb ?_) (Real.rpow_nonneg two_pos.le _)
          have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
          nlinarith
      _ = _ := by rw [Real.rpow_natCast]
  have h3 : ((2 : ℝ) ^ (-(1 / 2 * κ * θ * m)))⁻¹ ^ k = (2 : ℝ) ^ (1 / 2 * κ * θ * m * k) := by
    rw [← Real.rpow_neg two_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
  rw [h3]
  calc C * (2 : ℝ) ^ (1 / 2 * κ * θ * m * k) * u ^ n₁ ≤ C * (2 : ℝ) ^ (1 / 2 * κ * θ * m * k) * (b₂⁻¹ ^ k * (2 : ℝ) ^ (-(θ * m) * (κ * k))) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hC (Real.rpow_nonneg two_pos.le _))
    _ = C * b₂⁻¹ ^ k * ((2 : ℝ) ^ (1 / 2 * κ * θ * m * k) * (2 : ℝ) ^ (-(θ * m) * (κ * k))) := by ring
    _ = C * b₂⁻¹ ^ k * (2 : ℝ) ^ (-(1 / 2 * κ * θ * k * m)) := by rw [← Real.rpow_add two_pos]; congr 2; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (by positivity)
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
        nlinarith

end NonposCharge.Proofs.Cnt
