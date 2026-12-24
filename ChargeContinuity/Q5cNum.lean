import ChargeContinuity.Q5cDet

/-!
# `StQ5c`, the opening radius: the numbers

`N₁`, `N₄`: depth for `StD1`, `StD4` (`exists_depth`). `dep` = `K₀(X) = (C₄+1) X² (N₄ + 1 + X²) + Φ₄(X²)`: depth of the contacts at `t` with margin `c₁/X²`. `δ = c₁/(2X²)`: their margin at `s`. The level of the join is `k = ⌈Y(X)⌉`, `Y = lev`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist)
open ChargeContinuity.Skel
open ChargeContinuity.A1 (InT)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.Q5c

/-- the depth which makes the failure probability small -/
theorem exists_depth {C c p : ℝ} (hc : 0 < c) (hp : 0 < p) : ∃ N : ℝ, 1 ≤ N ∧ C * Real.exp (-(c * N)) ≤ p := by
  refine ⟨max 1 (C / (p * c)), le_max_left _ _, ?_⟩
  set N := max 1 (C / (p * c))
  have h1 : C ≤ N * (p * c) := (div_le_iff₀ (by positivity)).1 (le_max_right _ _)
  have h2 : c * N ≤ Real.exp (c * N) := by linarith [Real.add_one_le_exp (c * N)]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  nlinarith

/-- the depth `K₀(X)` of the contacts -/
def dep (C₄ N₄ : ℝ) (Φ₄ : ℝ → ℝ) (X : ℝ) : ℝ := (C₄ + 1) * (X ^ 2 * (N₄ + 1 + X ^ 2)) + Φ₄ (X ^ 2)

/-- the level `Y(X)` of the join -/
def lev (C₁ N₁ c₀ c₁ b L ρ : ℝ) (Φ₁ K₀ : ℝ → ℝ) (X : ℝ) : ℝ :=
  (C₁ + 1) * (N₁ + K₀ X) + Φ₁ (2 / c₁ * X ^ 2) + (b + C₁ + 1) * (2 / (c₀ * c₁)) * (X * X ^ 2) + (L + 1) * (2 / c₁) * X ^ 2 + 80 / ρ + 10 * X

theorem inT_dep {C₄ N₄ : ℝ} {Φ₄ : ℝ → ℝ} (hC : 0 < C₄) (hN : 1 ≤ N₄) (hΦ : InT Φ₄) : InT (dep C₄ N₄ Φ₄) :=
  (((InT.id.pow 2).mul ((InT.const (by linarith)).add (InT.id.pow 2))).const_mul (by linarith)).add (hΦ.comp (InT.id.pow 2))

theorem inT_lev {C₁ N₁ c₀ c₁ b L ρ : ℝ} {Φ₁ K₀ : ℝ → ℝ} (hC : 0 < C₁) (hN : 1 ≤ N₁) (hc₀ : 0 < c₀) (hc₀' : c₀ ≤ 1) (hc₁ : 0 < c₁) (hc₁' : c₁ ≤ 1) (hb : 0 < b) (hL : 0 < L) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hΦ : InT Φ₁) (hK : InT K₀) :
    InT (lev C₁ N₁ c₀ c₁ b L ρ Φ₁ K₀) := by
  have h1 : 1 ≤ 2 / c₁ := by rw [le_div_iff₀ hc₁]; linarith
  have h2 : 1 ≤ 2 / (c₀ * c₁) := by rw [le_div_iff₀ (by positivity)]; nlinarith
  exact (((((((InT.const hN).add hK).const_mul (by linarith)).add (hΦ.comp ((InT.id.pow 2).const_mul h1))).add ((InT.id.mul (InT.id.pow 2)).const_mul (one_le_mul_of_one_le_of_one_le (by linarith) h2))).add
    ((InT.id.pow 2).const_mul (one_le_mul_of_one_le_of_one_le (by linarith) h1))).add (InT.const (by rw [le_div_iff₀ hρ]; linarith))).add (InT.id.const_mul (by norm_num))

section Num
variable {C₁ N₁ c₀ c₁ b L ρ X : ℝ} {Φ₁ K₀ : ℝ → ℝ}

/-- the summands of `Y` -/
theorem parts (hC : 0 < C₁) (hN : 1 ≤ N₁) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc₁' : c₁ ≤ 1) (hb : 0 < b) (hL : 0 < L) (hρ : 0 < ρ) (hΦ : InT Φ₁) (hK : InT K₀) (hX : 1 ≤ X) {Y : ℝ} (hY : Y = lev C₁ N₁ c₀ c₁ b L ρ Φ₁ K₀ X) :
    C₁ * (N₁ + K₀ X) + Φ₁ (2 / c₁ * X ^ 2) ≤ Y ∧ K₀ X ≤ Y ∧ (b + C₁ + 1) * (2 / (c₀ * c₁)) * (X * X ^ 2) ≤ Y ∧ L * (2 / c₁) * X ^ 2 ≤ Y ∧ 2 / c₁ * X ^ 2 ≤ Y ∧ 80 / ρ ≤ Y ∧ 10 * X ≤ Y := by
  have hX0 : 0 < X := by linarith
  have i1 : 1 ≤ K₀ X := hK.one_le X hX
  have i2 : 1 ≤ Φ₁ (2 / c₁ * X ^ 2) := hΦ.one_le _ (one_le_mul_of_one_le_of_one_le (by rw [le_div_iff₀ hc₁]; linarith) (one_le_pow₀ hX))
  have i3 : 0 < (b + C₁ + 1) * (2 / (c₀ * c₁)) * (X * X ^ 2) := by positivity
  have i4 : 0 < L * (2 / c₁) * X ^ 2 := by positivity
  have i5 : 0 < 2 / c₁ * X ^ 2 := by positivity
  have i6 : 0 < 80 / ρ := by positivity
  have i7 : 0 < C₁ * (N₁ + K₀ X) := by positivity
  have e : Y = C₁ * (N₁ + K₀ X) + (N₁ + K₀ X) + Φ₁ (2 / c₁ * X ^ 2) + (b + C₁ + 1) * (2 / (c₀ * c₁)) * (X * X ^ 2) + L * (2 / c₁) * X ^ 2 + 2 / c₁ * X ^ 2 + 80 / ρ + 10 * X := by rw [hY]; unfold lev; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- the mesh at the level `⌈Y⌉` -/
theorem mesh_ok {Y : ℝ} (hρ : 0 < ρ) (hY : 0 ≤ Y) (h : 80 / ρ ≤ Y) : 6 * msh ⌈Y⌉₊ ≤ ρ / 8 ∧ 2 * (Real.exp (Y + 2))⁻¹ ≤ msh ⌈Y⌉₊ := by
  have hk : Y ≤ ⌈Y⌉₊ := Nat.le_ceil _
  have hk' : (⌈Y⌉₊ : ℝ) < Y + 1 := Nat.ceil_lt_add_one hY
  generalize ⌈Y⌉₊ = k at *
  have he1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2k0 : (0 : ℝ) < 2 ^ k := by positivity
  constructor
  · have hmk : msh k * k ≤ 1 := by
      have h2k : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
      rw [msh, inv_pow, inv_mul_le_iff₀ h2k0, mul_one]; exact h2k
    have h80 : 80 ≤ k * ρ := (div_le_iff₀ hρ).1 (h.trans hk)
    have h1 := mul_le_mul_of_nonneg_left h80 (msh_pos k).le
    have h2 := mul_le_mul_of_nonneg_right hmk hρ.le
    rw [mul_assoc] at h2
    linarith
  · have h2 : (2 : ℝ) ^ k ≤ Real.exp (Y + 1) := by
      calc (2 : ℝ) ^ k ≤ Real.exp 1 ^ k := pow_le_pow_left₀ zero_le_two he1 _
        _ = Real.exp k := by rw [← Real.exp_nat_mul, mul_one]
        _ ≤ _ := Real.exp_le_exp.2 hk'.le
    have h3 : 2 * Real.exp (Y + 1) ≤ Real.exp (Y + 2) := by
      rw [show Y + 2 = 1 + (Y + 1) by ring, Real.exp_add 1]
      exact mul_le_mul_of_nonneg_right he1 (Real.exp_pos _).le
    rw [msh, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), ← div_eq_inv_mul, le_div_iff₀ h2k0]
    linarith

/-- the price of the join -/
theorem cost_ok {s k : ℝ} (hC : 0 < C₁) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hX : 1 ≤ X) (hs : s ≤ b) (hk : (b + C₁ + 1) * (2 / (c₀ * c₁)) * (X * X ^ 2) ≤ k) :
    C₁ * Real.exp (s * X - c₀ * (c₁ / (2 * X ^ 2)) * k) ≤ X⁻¹ := by
  have hX0 : 0 < X := by linarith
  have h5 : (b + C₁ + 1) * X ≤ c₀ * (c₁ / (2 * X ^ 2)) * k := by
    calc (b + C₁ + 1) * X = c₀ * (c₁ / (2 * X ^ 2)) * ((b + C₁ + 1) * (2 / (c₀ * c₁)) * (X * X ^ 2)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hk (by positivity)
  have h6 : s * X ≤ b * X := mul_le_mul_of_nonneg_right hs hX0.le
  have h6' : C₁ ≤ C₁ * X := le_mul_of_one_le_right hC.le hX
  have h7 : s * X - c₀ * (c₁ / (2 * X ^ 2)) * k ≤ -C₁ + -X := by linarith
  have h8 : C₁ ≤ Real.exp C₁ := by linarith [Real.add_one_le_exp C₁]
  have h9 : X ≤ Real.exp X := by linarith [Real.add_one_le_exp X]
  calc _ ≤ Real.exp C₁ * Real.exp (-C₁ + -X) := mul_le_mul h8 (Real.exp_le_exp.2 h7) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = (Real.exp X)⁻¹ := by rw [← Real.exp_add, add_neg_cancel_left, Real.exp_neg]
    _ ≤ _ := inv_anti₀ hX0 h9

/-- the depth of `StD4`(b) is at most `K₀(X)` -/
theorem dep_ok {C₄ N₄ : ℝ} {Φ₄ : ℝ → ℝ} (hC : 0 < C₄) (hN : 1 ≤ N₄) (hΦ : InT Φ₄) (hX : 1 ≤ X) : X ≤ dep C₄ N₄ Φ₄ X ∧ C₄ * X ^ 2 * (N₄ + Real.log (X ^ 2) + Real.log (1 / (1 / 2 : ℝ))) + Φ₄ (X ^ 2) ≤ dep C₄ N₄ Φ₄ X := by
  have hX0 : 0 < X := by linarith
  have hX2 : 1 ≤ X ^ 2 := one_le_pow₀ hX
  have l4 : 0 ≤ X ^ 2 * (N₄ + 1 + X ^ 2) := by positivity
  unfold dep
  constructor
  · have h5 : 0 < Φ₄ (X ^ 2) := hΦ.pos hX2
    have h6 : X ≤ X ^ 2 := le_self_pow₀ hX two_ne_zero
    have h7 : X ^ 2 ≤ X ^ 2 * (N₄ + 1 + X ^ 2) := le_mul_of_one_le_right (by positivity) (by linarith)
    have h8 : X ^ 2 * (N₄ + 1 + X ^ 2) ≤ (C₄ + 1) * (X ^ 2 * (N₄ + 1 + X ^ 2)) := le_mul_of_one_le_left l4 (by linarith)
    linarith
  · have l1 : Real.log (X ^ 2) ≤ X ^ 2 := by linarith [Real.log_le_sub_one_of_pos (show 0 < X ^ 2 by positivity)]
    have l2 : Real.log (1 / (1 / 2 : ℝ)) ≤ 1 := by rw [one_div_one_div]; linarith [Real.log_two_lt_d9]
    have l3 : C₄ * X ^ 2 * (N₄ + Real.log (X ^ 2) + Real.log (1 / (1 / 2 : ℝ))) ≤ C₄ * X ^ 2 * (N₄ + 1 + X ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith

/-- the margin `δ = c₁/(2X²)` -/
theorem margin_ok {F r : ℝ} (hc₁ : 0 < c₁) (hc₁' : c₁ ≤ 1) (hX : 1 ≤ X) (hF : 0 < F) (h1 : L * (2 / c₁) * X ^ 2 ≤ F) (h2 : 2 / c₁ * X ^ 2 ≤ F) (hr0 : 0 ≤ r) (hr : r ≤ F⁻¹) :
    L * r ≤ c₁ / (2 * X ^ 2) ∧ c₁ / (2 * X ^ 2) ≤ X⁻¹ ∧ F⁻¹ ≤ c₁ / (2 * X ^ 2) := by
  have hX0 : 0 < X := by linarith
  have hδ : 0 < c₁ / (2 * X ^ 2) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · calc L * r = c₁ / (2 * X ^ 2) * (L * (2 / c₁) * X ^ 2 * r) := by field_simp
      _ ≤ c₁ / (2 * X ^ 2) * (F * F⁻¹) := mul_le_mul_of_nonneg_left (mul_le_mul h1 hr hr0 hF.le) hδ.le
      _ = _ := by rw [mul_inv_cancel₀ hF.ne', mul_one]
  · rw [div_le_iff₀ (by positivity)]
    have : X⁻¹ * (2 * X ^ 2) = 2 * X := by field_simp
    rw [this]; linarith
  · rw [show c₁ / (2 * X ^ 2) = (2 / c₁ * X ^ 2)⁻¹ by field_simp]
    exact inv_anti₀ (by positivity) h2

end Num

end ChargeContinuity.Q5c
