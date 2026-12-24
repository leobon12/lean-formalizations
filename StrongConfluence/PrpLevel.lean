import StrongConfluence.ChnMain

/-!
# The short cut, part 1: the deterministic level `m_*`

* **`level`**: for `0 < σ < 1/2`, `η > 0` there is `C` such that for all `δ ∈ (0,1]` some level `m_* ≤ C (1 + log(1/δ))` has, for all `k ≥ m_*`: `100 Π(k) 2^{-k} ≤ δ`, `10 · 2^{-k} ≤ δ/3` and `(10/(δ/3)) ∑_j 2^{-(1-2σ)(k+j)} ≤ η`.
* `exp_level`: then `e^{A m_*} ≤ e^{AC} δ^{-AC}`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open StrongConfluence.Chn

namespace StrongConfluence.Prp

theorem poly_le (R : ℝ) (hR : 0 ≤ R) {θ : ℝ} (hθ : 2⁻¹ < θ) : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 100 * (Pol R k * 2⁻¹ ^ k) ≤ C * θ ^ k := by
  have hθ0 : 0 < θ := lt_trans (by norm_num) hθ
  obtain ⟨B, hB⟩ := (tendsto_poly 2 (a := 2⁻¹ / θ) (by positivity) ((div_lt_one hθ0).2 hθ)).bddAbove_range
  have hB' : ∀ k : ℕ, ((k : ℝ) + 1) ^ 2 * (2⁻¹ / θ) ^ k ≤ B := fun k => hB ⟨k, rfl⟩
  refine ⟨100 * (10 + R) * (|B| + 1), by positivity, fun k => ?_⟩
  have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have h2 : Pol R k ≤ (10 + R) * ((k : ℝ) + 1) ^ 2 := by unfold Pol; nlinarith
  have h3 := hB' k
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at h3
  have h4 : B * θ ^ k ≤ (|B| + 1) * θ ^ k := mul_le_mul_of_nonneg_right (by linarith [le_abs_self B]) (by positivity)
  calc 100 * (Pol R k * 2⁻¹ ^ k) ≤ 100 * ((10 + R) * ((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k) := by gcongr
    _ = 100 * (10 + R) * (((k : ℝ) + 1) ^ 2 * 2⁻¹ ^ k) := by ring
    _ ≤ 100 * (10 + R) * ((|B| + 1) * θ ^ k) := mul_le_mul_of_nonneg_left (h3.trans h4) (by positivity)
    _ = _ := by ring

theorem level (R : ℝ) (hR : 0 ≤ R) {σ η : ℝ} (hσ : 0 < σ) (hσ' : σ < 1 / 2) (hη : 0 < η) : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ m : ℕ, (m : ℝ) ≤ C * (1 + Real.log (1 / δ)) ∧
    ∀ k ≥ m, 100 * (Pol R k * 2⁻¹ ^ k) ≤ δ ∧ 10 * (1 / 2 : ℝ) ^ k ≤ δ / 3 ∧ 10 / (δ / 3) * ∑' j : ℕ, (2 : ℝ) ^ (-((1 - 2 * σ) * ((k + j : ℕ) : ℝ))) ≤ η := by
  set θ : ℝ := (2 : ℝ) ^ (-(1 - 2 * σ)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hθ2 : 2⁻¹ < θ := by
    rw [hθ, ← Real.rpow_neg_one]; exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
  have hpow : ∀ n : ℕ, (2 : ℝ) ^ (-((1 - 2 * σ) * (n : ℝ))) = θ ^ n := fun n => by
    rw [hθ, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
  have hsum : ∀ k : ℕ, ∑' j : ℕ, (2 : ℝ) ^ (-((1 - 2 * σ) * ((k + j : ℕ) : ℝ))) = θ ^ k * (1 - θ)⁻¹ := fun k => by
    simp only [hpow, pow_add]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hθ0.le hθ1]
  obtain ⟨C₀, hC₀, h₀⟩ := poly_le R hR hθ2
  have h1θ : 0 < 1 - θ := by linarith
  set C₁ : ℝ := C₀ + 30 + 30 * (1 - θ)⁻¹ / η with hC₁
  have hx : 0 < 30 * (1 - θ)⁻¹ / η := by positivity
  have hC₁1 : 1 < C₁ := by linarith
  set l : ℝ := Real.log (1 / θ) with hl
  have hl0 : 0 < l := Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hθ0).2 hθ1)
  have hlC := Real.log_pos hC₁1
  refine ⟨Real.log C₁ / l + 1 / l + 1, by positivity, fun δ hδ hδ1 => ⟨⌈Real.log (C₁ / δ) / l⌉₊, ?_, fun k hk => ?_⟩⟩
  · have hd : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ hδ).2 hδ1)
    have e : Real.log (C₁ / δ) = Real.log C₁ + Real.log (1 / δ) := by
      rw [← Real.log_mul (by linarith) (by positivity), mul_one_div]
    have h2 := (Nat.ceil_lt_add_one (a := Real.log (C₁ / δ) / l) (by rw [e]; positivity)).le
    refine h2.trans ?_
    rw [e, add_div]
    have h3 : 0 ≤ Real.log C₁ / l * Real.log (1 / δ) := by positivity
    have h4 : 0 ≤ 1 / l := by positivity
    have h5 : Real.log (1 / δ) / l = 1 / l * Real.log (1 / δ) := by ring
    rw [h5]; nlinarith
  · have hk1 : Real.log (C₁ / δ) ≤ k * l := (div_le_iff₀ hl0).1 (Nat.ceil_le.1 hk)
    have key : C₁ * θ ^ k ≤ δ := by
      have h2 : C₁ / δ ≤ Real.exp (k * l) := (Real.log_le_iff_le_exp (by positivity)).1 hk1
      rw [Real.exp_nat_mul, hl, Real.exp_log (by positivity), one_div, inv_pow, div_le_iff₀ hδ, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at h2
      exact h2
    have ht : 0 < θ ^ k := by positivity
    have k1 : C₀ * θ ^ k ≤ δ := le_trans (mul_le_mul_of_nonneg_right (by linarith) ht.le) key
    have k2 : 30 * θ ^ k ≤ δ := le_trans (mul_le_mul_of_nonneg_right (by linarith) ht.le) key
    have k3 : 30 * (1 - θ)⁻¹ / η * θ ^ k ≤ δ := le_trans (mul_le_mul_of_nonneg_right (by linarith) ht.le) key
    refine ⟨(h₀ k).trans k1, ?_, ?_⟩
    · have : (1 / 2 : ℝ) ^ k ≤ θ ^ k := pow_le_pow_left₀ (by norm_num) (by rw [one_div]; exact hθ2.le) k
      linarith
    · rw [hsum]
      have e : 10 / (δ / 3) * (θ ^ k * (1 - θ)⁻¹) = (30 * (1 - θ)⁻¹ / η * θ ^ k) / δ * η := by field_simp; ring
      rw [e]
      exact mul_le_of_le_one_left hη.le ((div_le_one hδ).2 k3)

theorem exp_level {A C δ : ℝ} (hA : 0 ≤ A) {m : ℕ} (hδ : 0 < δ) (h : (m : ℝ) ≤ C * (1 + Real.log (1 / δ))) : Real.exp (A * m) ≤ Real.exp (A * C) * δ ^ (-(A * C)) := by
  rw [Real.rpow_def_of_pos hδ, ← Real.exp_add]
  refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left h hA).trans (le_of_eq ?_))
  rw [one_div, Real.log_inv]; ring

end StrongConfluence.Prp
