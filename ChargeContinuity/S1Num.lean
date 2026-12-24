import ChargeContinuity.A1

/-!
# `StS1`, the numbers

`ε = 1/(Bx)`, `x = 1/u`, `B = 8(L+1)`, `n = ⌊cε/δ⌋`, `δ = |s-t|`, `k = n/Λ(Bx)`, `Ψ(x) = A x² Θ(x)`.
-/

set_option autoImplicit false
noncomputable section
open Set

namespace ChargeContinuity.S1

/-- the growth function: `Θ` bounds the three functions of `StP6`, `StR9` at `Bx` -/
theorem exists_growth {Λ Φ Φ' : ℝ → ℝ} (h1 : A1.InT Λ) (h2 : A1.InT Φ) (h3 : A1.InT Φ') {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) :
    ∃ Θ : ℝ → ℝ, A1.InT (fun x => A * (x * x * Θ x)) ∧ ∀ x, 1 ≤ x → 1 ≤ Θ x ∧ 1 ≤ Λ (B * x) ∧ Λ (B * x) ≤ Θ x ∧ Φ (B * x) ≤ Θ x ∧ Φ' (B * x) ≤ Θ x := by
  have hB' := A1.InT.id.const_mul hB
  refine ⟨fun x => Λ (B * x) + Φ (B * x) + Φ' (B * x), (((A1.InT.id.mul A1.InT.id).mul (((h1.comp hB').add (h2.comp hB')).add (h3.comp hB'))).const_mul hA), fun x hx => ?_⟩
  have hx' : 1 ≤ B * x := one_le_mul_of_one_le_of_one_le hB hx
  have a1 := h1.one_le _ hx'; have a2 := h2.one_le _ hx'; have a3 := h3.one_le _ hx'
  exact ⟨by linarith, a1, by linarith, by linarith, by linarith⟩

/-- **the choice of `n`** -/
theorem choice {c B x δ l T : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hB : 1 ≤ B) (hx : 1 ≤ x) (hδ : 0 < δ) (hl : 1 ≤ l) (hlT : l ≤ T)
    (h : 2 * B ^ 2 / c ^ 2 * (x * x * T) ≤ 1 / δ) :
    ∃ n : ℕ, T ≤ n ∧ δ * n ≤ c * (1 / (B * x)) ∧ B * x ≤ c * (n / l) ∧ 1 / (2 * B ^ 2 / c ^ 2 * (x * x * T) * δ) ≤ c * (n / l) := by
  have hT : 1 ≤ T := hl.trans hlT
  have hB0 : 0 < B := by linarith
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := by linarith
  have hl0 : 0 < l := by linarith
  have hy : 1 ≤ B * x := one_le_mul_of_one_le_of_one_le hB hx
  have hy0 : 0 < B * x := by linarith
  set y := B * x with hydef
  have hr : 2 * B ^ 2 / c ^ 2 * (x * x * T) = 2 * y * y * T / c ^ 2 := by rw [hydef]; ring
  rw [hr] at h ⊢
  have hδ' : 2 * y * y * T ≤ c ^ 2 * (1 / δ) := by
    rw [div_le_iff₀ (by positivity)] at h; linarith
  -- `q = c ε / δ`
  set q := c * (1 / y) * (1 / δ) with hq
  have hq0 : 0 ≤ q := by positivity
  have hqy : c * q * y = c ^ 2 * (1 / δ) := by rw [hq]; field_simp
  have h1 : 2 * y * T ≤ c * q := by
    have : 2 * y * T * y ≤ c * q * y := by rw [hqy]; linarith
    exact le_of_mul_le_mul_right this hy0
  have h2 : 2 * T ≤ q := by
    have h3 : c * q ≤ q := by nlinarith
    nlinarith
  refine ⟨⌊q⌋₊, ?_⟩
  have hf1 : (⌊q⌋₊ : ℝ) ≤ q := Nat.floor_le hq0
  have hf2 : q / 2 ≤ ⌊q⌋₊ := by linarith [Nat.lt_floor_add_one q]
  have h4 : c * (q / 2 / T) ≤ c * (⌊q⌋₊ / l) := by gcongr
  refine ⟨by linarith, ?_, le_trans ?_ h4, le_trans ?_ h4⟩
  · calc δ * (⌊q⌋₊ : ℝ) ≤ δ * q := by gcongr
      _ = c * (1 / y) := by rw [hq]; field_simp
  · rw [← mul_div_assoc, le_div_iff₀ hT0]; linarith
  · have e1 : c * (q / 2 / T) = c ^ 2 / (2 * y * T * δ) := by rw [hq]; field_simp
    have e2 : 1 / (2 * y * y * T / c ^ 2 * δ) = c ^ 2 / (2 * y * y * T * δ) := by field_simp
    have h5 : 2 * y * T ≤ 2 * y * y * T := by
      have : 2 * y * T * 1 ≤ 2 * y * T * y := by gcongr
      linarith
    rw [e1, e2]
    gcongr

/-- **the error is at most `u`** -/
theorem error_le {c L u k : ℝ} (hc1 : c ≤ 1) (hL : 0 ≤ L) (hu : 0 < u) (hk : 0 ≤ k) (h : 8 * (L + 1) * (1 / u) ≤ c * k) :
    L * (2 * (1 / (8 * (L + 1) * (1 / u))) + Real.exp (-(c * k)) + Real.exp (-k)) ≤ u := by
  have hL1 : 0 < L + 1 := by linarith
  set y := 8 * (L + 1) * (1 / u) with hy
  have hy0 : 0 < y := by positivity
  have h1 : Real.exp (-(c * k)) ≤ 1 / y := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hy0 (by linarith [Real.add_one_le_exp (c * k)])
  have h2 : Real.exp (-k) ≤ Real.exp (-(c * k)) := Real.exp_le_exp.2 (by nlinarith)
  have h3 : 1 / y = u / (8 * (L + 1)) := by rw [hy]; field_simp
  have h4 : L * (4 * (1 / y)) ≤ u := by
    rw [h3, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  refine le_trans ?_ h4
  gcongr
  linarith

end ChargeContinuity.S1
