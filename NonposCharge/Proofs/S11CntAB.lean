import NonposCharge.Proofs.S11CntX
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Proposition 11.17 (`prop:count`), Step 6: the conditions for large `m`
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal Nat

namespace NonposCharge.Proofs.Cnt

/-- Powers grow slower than exponentials. -/
theorem exists_poly {c : ℝ} (hc : 0 < c) (C : ℝ) (N : ℕ) : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → C * ((m : ℝ) + 1) ^ N ≤ (2 : ℝ) ^ (c * m) := by
  have h1 : (1 : ℝ) < (2 : ℝ) ^ c := Real.one_lt_rpow one_lt_two hc
  have h2 := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) N h1).def (show 0 < ((|C| + 1) * 2 ^ N)⁻¹ by positivity)
  obtain ⟨m₀, h⟩ := eventually_atTop.1 h2
  refine ⟨max m₀ 1, fun m hm => ?_⟩
  have h3 := h m ((le_max_left _ _).trans hm)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (le_max_right _ _).trans hm
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity), ← Real.rpow_natCast ((2 : ℝ) ^ c), ← Real.rpow_mul two_pos.le] at h3
  refine le_trans ?_ h3
  calc C * ((m : ℝ) + 1) ^ N ≤ (|C| + 1) * (2 * m) ^ N := by
        refine mul_le_mul (by linarith [le_abs_self C]) (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- The conditions for large `m`. -/
theorem num_conds {γ θ b₂ Ac ℓ₀ κ Cr : ℝ} {k : ℕ} (hγ : 1 ≤ γ) (hθ0 : 0 < θ) (hAc : 1 ≤ Ac) (hℓ : 0 < ℓ₀) (hκ1 : κ ≤ 1) (hCr : 1 ≤ Cr) (hk0 : (1 : ℝ) ≤ k) :
    ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m → b₂⁻¹ * (2 : ℝ) ^ (-(θ * m)) ≤ 1 ∧ ∀ u : ℝ, 0 < u → 1 / 2 * Ac⁻¹ * (2 : ℝ) ^ (-(γ * (2 * m + 3))) ≤ u → u ≤ b₂⁻¹ * (2 : ℝ) ^ (-(θ * m)) →
      (2 * k : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 * κ * θ * m)) / (Cr * ((m : ℝ) + 1) ^ 2 * u) ∧ (2 : ℝ) ^ (-(6 * γ * m)) ≤ 1 / 8 * ℓ₀ * k * u := by
  obtain ⟨m₂, h2⟩ := exists_poly hθ0 b₂⁻¹ 0
  obtain ⟨m₃, h3⟩ := exists_poly (show 0 < θ / 2 by linarith) (2 * k * Cr * b₂⁻¹) 2
  obtain ⟨m₄, h4⟩ := exists_poly one_pos (16 * Ac / ℓ₀ * (2 : ℝ) ^ (3 * γ)) 0
  refine ⟨max m₂ (max m₃ m₄), fun m hm => ?_⟩
  replace h2 := h2 m ((le_max_left _ _).trans hm)
  replace h3 := h3 m (((le_max_left _ _).trans (le_max_right _ _)).trans hm)
  replace h4 := h4 m (((le_max_right _ _).trans (le_max_right _ _)).trans hm)
  rw [pow_zero, mul_one] at h2 h4
  rw [one_mul] at h4
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  refine ⟨by rw [Real.rpow_neg two_pos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos two_pos _)]; exact h2, fun u hu q1 q2 => ⟨?_, ?_⟩⟩
  · obtain ⟨τ₀, hτ⟩ : ∃ τ₀, τ₀ = (2 : ℝ) ^ (-(1 / 2 * κ * θ * m)) := ⟨_, rfl⟩
    rw [← hτ, le_div_iff₀ (by positivity)]
    have a1 : (2 : ℝ) ^ (-(θ / 2 * m)) ≤ τ₀ := by
      rw [hτ]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg ?_)
      have : κ * θ ≤ θ := by nlinarith
      nlinarith
    have a2 : (2 : ℝ) ^ (θ / 2 * m) * (2 : ℝ) ^ (-(θ * m)) = (2 : ℝ) ^ (-(θ / 2 * m)) := by rw [← Real.rpow_add two_pos]; congr 1; ring
    calc 2 * (k : ℝ) * (Cr * ((m : ℝ) + 1) ^ 2 * u) ≤ 2 * k * (Cr * ((m : ℝ) + 1) ^ 2 * (b₂⁻¹ * (2 : ℝ) ^ (-(θ * m)))) := by gcongr
      _ = 2 * k * Cr * b₂⁻¹ * ((m : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (-(θ * m)) := by ring
      _ ≤ (2 : ℝ) ^ (θ / 2 * m) * (2 : ℝ) ^ (-(θ * m)) := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg two_pos.le _)
      _ ≤ τ₀ := a2.trans_le a1
  · have a1 : (2 : ℝ) ^ (-(6 * γ * m)) ≤ (2 : ℝ) ^ (-(γ * (2 * m + 3))) * (2 : ℝ) ^ (3 * γ) * (2 : ℝ) ^ (-(m : ℝ)) := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
    have a2 : (2 : ℝ) ^ (3 * γ) * (2 : ℝ) ^ (-(m : ℝ)) ≤ ℓ₀ / (16 * Ac) := by
      rw [Real.rpow_neg two_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos two_pos _)]
      calc (2 : ℝ) ^ (3 * γ) = ℓ₀ / (16 * Ac) * (16 * Ac / ℓ₀ * (2 : ℝ) ^ (3 * γ)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
    have a3 : (0 : ℝ) < (2 : ℝ) ^ (-(γ * (2 * m + 3))) := Real.rpow_pos_of_pos two_pos _
    calc (2 : ℝ) ^ (-(6 * γ * m)) ≤ (2 : ℝ) ^ (-(γ * (2 * m + 3))) * (ℓ₀ / (16 * Ac)) := a1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left a2 a3.le)
      _ = 1 / 8 * ℓ₀ * 1 * (1 / 2 * Ac⁻¹ * (2 : ℝ) ^ (-(γ * (2 * m + 3)))) := by field_simp; ring
      _ ≤ _ := by gcongr

/-- The size of `n`. -/
theorem num_n {n : ℕ} {τ₀ R u X : ℝ} (hn : n = ⌈τ₀ / (R * u)⌉₊) (hu : 0 < u) (hu1 : u ≤ 1) (hR : 1 ≤ R) (hτ0 : 0 < τ₀) (hτ1 : τ₀ ≤ 1) (hX : 0 ≤ X) : τ₀ / (R * u) ≤ n ∧ (n : ℝ) ≤ (2 + X) / u := by
  have hR0 : 0 < R := by linarith
  refine ⟨hn ▸ Nat.le_ceil _, ?_⟩
  have a1 : (n : ℝ) < τ₀ / (R * u) + 1 := hn ▸ Nat.ceil_lt_add_one (by positivity)
  have a2 : τ₀ / (R * u) ≤ 1 / u := div_le_div₀ zero_le_one hτ1 hu (by nlinarith)
  have a3 : 1 ≤ 1 / u := by rw [le_div_iff₀ hu]; linarith
  have a4 : (2 + X) / u = 1 / u + 1 / u + X / u := by ring
  have a5 : 0 ≤ X / u := by positivity
  linarith

theorem num_N₃ {M k N₃ : ℕ} {As ℓ₀ u δ : ℝ} (hN₃ : 5 * (M : ℝ) ^ 2 * (k + 4 * As * k) ≤ N₃) (hu : 0 < u) (hℓ1 : ℓ₀ ≤ 1) (hδ : δ ≤ 1 / 8 * ℓ₀ * k * u) : 5 * (M : ℝ) ^ 2 * (δ + 4 * As * k * u) / u ≤ N₃ := by
  refine le_trans ?_ hN₃
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ hu]
  have h1 : 0 ≤ k * u := by positivity
  nlinarith

end NonposCharge.Proofs.Cnt
