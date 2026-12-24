import ChargeContinuity.D9Geo
import ChargeContinuity.A1

/-!
# `StD9`, part 5: the numbers

`Φ(x) = B x exp(B W(x))`, `W` a polynomial which bounds `J + 1`, `k + 1`, `2^k` and the size `C²y` of the data of `StD7`, `StD8`. `Big` collects what is used of `F = Φ(1/v)`.
-/

set_option autoImplicit false
noncomputable section
open Set
open ChargeContinuity.Skel

namespace ChargeContinuity.D9

/-- `k + 1 ≤ 2^k` -/
theorem succ_le_inv (k : ℕ) : (k : ℝ) + 1 ≤ (msh k)⁻¹ := by
  rw [msh_inv]; exact_mod_cast Nat.lt_two_pow_self (n := k)

/-- the union bound over `n J` trials and two parameters -/
theorem union_num {C n J p y : ℝ} (hC : 0 < C) (hn : 0 ≤ n) (hJ : 0 ≤ J) (hp : 0 < p) (hy : y = 8 * C * (n * J + 1) / p + 1) : n * (J * 2) * (C * Real.exp (-y)) ≤ p / 4 := by
  have hy0 : 0 < y := by rw [hy]; positivity
  have h1 : Real.exp (-y) ≤ 1 / y := by
    rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le hy0 (by linarith [Real.add_one_le_exp y])
  have h2 : p * y = 8 * C * (n * J + 1) + p := by rw [hy]; field_simp
  calc n * (J * 2) * (C * Real.exp (-y)) ≤ n * (J * 2) * (C * (1 / y)) := by gcongr
    _ = 2 * C * (n * J) / y := by ring
    _ ≤ p / 4 := by
      rw [div_le_iff₀ hy0]
      have : 0 ≤ C * (n * J) := by positivity
      nlinarith

/-- the number of the trials -/
theorem count_num {L c v : ℝ} (hc : 0 < c) (hL : 0 ≤ L) (hv : 0 < v) (hv1 : v < 1 / 10) : ∃ J : ℕ, L ≤ c * (v / 4) ^ 2 * J / 2 ∧ (J : ℝ) + 1 ≤ (32 * L / c + 2) * (1 / v) ^ 2 := by
  have hx : 1 ≤ (1 / v) ^ 2 := one_le_pow₀ (by rw [le_div_iff₀ hv]; linarith)
  refine ⟨⌈32 * L / c * (1 / v) ^ 2⌉₊, ?_, ?_⟩
  · have h1 := Nat.le_ceil (32 * L / c * (1 / v) ^ 2)
    calc L = c * (v / 4) ^ 2 * (32 * L / c * (1 / v) ^ 2) / 2 := by field_simp; ring
      _ ≤ _ := by gcongr
  · have h1 := (Nat.ceil_lt_add_one (show 0 ≤ 32 * L / c * (1 / v) ^ 2 by positivity)).le
    linarith

/-- **`F` is large** against `B`, `x = 1/v`, the depth `k` and the size `N` of the data -/
structure Big (B x F N : ℝ) (k : ℕ) : Prop where
  add : k + N ≤ F
  exp : Real.exp N ≤ F
  expk : Real.exp (B * (k + 1)) ≤ F
  mulk : B * (k + 1) ≤ F
  mul : B * x * (B * (k + 1)) ≤ F
  le : B ≤ F

theorem big_of {B x W N : ℝ} {k : ℕ} (hB : 1 ≤ B) (hx : 1 ≤ x) (hN : 0 ≤ N) (hW : k + 1 + N ≤ W) : Big B x (B * x * Real.exp (B * W)) N k := by
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have hB0 : 0 < B := by linarith
  have hBx : 1 ≤ B * x := one_le_mul_of_one_le_of_one_le hB hx
  have h1 : B * W + 1 ≤ Real.exp (B * W) := Real.add_one_le_exp _
  have h2 : Real.exp (B * W) ≤ B * x * Real.exp (B * W) := le_mul_of_one_le_left (Real.exp_pos _).le hBx
  have h3 : W ≤ B * W := le_mul_of_one_le_left (by linarith) hB
  have h4 : B * (k + 1) ≤ B * W := by gcongr; linarith
  refine ⟨by linarith, (Real.exp_le_exp.2 (by linarith)).trans h2, (Real.exp_le_exp.2 h4).trans h2, by linarith, ?_, ?_⟩
  · gcongr; linarith
  · have h5 : B * 1 ≤ B * x := by gcongr
    have h6 : B * x * 1 ≤ B * x * Real.exp (B * W) := by
      have : 1 ≤ Real.exp (B * W) := by nlinarith
      gcongr
    linarith

/-- **The function `Φ`.** -/
theorem exists_Phi {C n p G L c B : ℝ} (hC : 1 ≤ C) (hn : 0 ≤ n) (hp : 0 < p) (hG : 1 ≤ G) (hL : 0 ≤ L) (hc : 0 < c) (hB : 1 ≤ B) : ∃ Φ : ℝ → ℝ, A1.InT Φ ∧ ∀ v : ℝ, 0 < v → v < 1 / 10 → ∃ J : ℕ, L ≤ c * (v / 4) ^ 2 * J / 2 ∧ (J : ℝ) ≤ Φ (1 / v) ∧
    ∀ k : ℕ, (msh k)⁻¹ ≤ G * ((J : ℝ) + 1) ^ 2 → (msh k)⁻¹ ≤ Φ (1 / v) ∧ Big B (1 / v) (Φ (1 / v)) (C * (C * (8 * C * (n * J + 1) / p + 1))) k := by
  have hC0 : 0 < C := by linarith
  have t0 : 0 ≤ 32 * L / c := by positivity
  have t1 : 0 ≤ 8 * C * (n + 1) / p := by positivity
  set K₁ : ℝ := 32 * L / c + 2 with hK₁
  set K₂ : ℝ := C ^ 2 * (8 * C * (n + 1) / p + 1) with hK₂
  have hK₂1 : 1 ≤ K₂ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) (by linarith)
  have ij : A1.InT fun x => K₁ * x ^ 2 := (A1.InT.id.pow 2).const_mul (by linarith)
  have iW : A1.InT fun x => G * (K₁ * x ^ 2) ^ 2 + K₂ * (K₁ * x ^ 2) := ((ij.pow 2).const_mul hG).add (ij.const_mul hK₂1)
  refine ⟨fun x => B * x * Real.exp (B * (G * (K₁ * x ^ 2) ^ 2 + K₂ * (K₁ * x ^ 2))), ((A1.InT.const hB).mul A1.InT.id).mul (iW.const_mul hB).exp, fun v hv hv1 => ?_⟩
  obtain ⟨J, hJ1, hJ2⟩ := count_num hc hL hv hv1
  have hx1 : 1 ≤ 1 / v := by rw [le_div_iff₀ hv]; linarith
  generalize 1 / v = x at hJ2 hx1 ⊢
  have hJ0 : (0 : ℝ) ≤ J := J.cast_nonneg
  have hjJ : (J : ℝ) + 1 ≤ K₁ * x ^ 2 := hJ2
  simp only
  generalize K₁ * x ^ 2 = j at hjJ ⊢
  have hj1 : 1 ≤ j := by linarith
  have hGj : 0 ≤ G * j ^ 2 := by positivity
  have hKj : j ≤ K₂ * j := le_mul_of_one_le_left (by linarith) hK₂1
  have hN' : C * (C * (8 * C * (n * J + 1) / p + 1)) ≤ K₂ * j := by
    have h1 : n * J + 1 ≤ (n + 1) * j := by nlinarith
    have h2 : 8 * C * (n * J + 1) / p + 1 ≤ (8 * C * (n + 1) / p + 1) * j := by
      calc 8 * C * (n * J + 1) / p + 1 ≤ 8 * C * ((n + 1) * j) / p + j := by gcongr
        _ = _ := by ring
    calc _ = C ^ 2 * (8 * C * (n * J + 1) / p + 1) := by ring
      _ ≤ C ^ 2 * ((8 * C * (n + 1) / p + 1) * j) := by gcongr
      _ = K₂ * j := by rw [hK₂]; ring
  have hN0 : 0 ≤ C * (C * (8 * C * (n * J + 1) / p + 1)) := by positivity
  have key : ∀ A, A ≤ G * j ^ 2 + K₂ * j → 0 ≤ A → A ≤ B * x * Real.exp (B * (G * j ^ 2 + K₂ * j)) := fun A h0 h1 => by
    have h3 : 0 ≤ G * j ^ 2 + K₂ * j := h1.trans h0
    calc A ≤ Real.exp A := by linarith [Real.add_one_le_exp A]
      _ ≤ Real.exp (B * (G * j ^ 2 + K₂ * j)) := Real.exp_le_exp.2 (h0.trans (le_mul_of_one_le_left h3 hB))
      _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le (one_le_mul_of_one_le_of_one_le hB hx1)
  refine ⟨J, hJ1, key J (by linarith) hJ0, fun k hk => ?_⟩
  have hkG : (msh k)⁻¹ ≤ G * j ^ 2 := hk.trans (by gcongr)
  exact ⟨key _ (by linarith) (inv_nonneg.2 (msh_pos k).le), big_of hB hx1 hN0 (by linarith [succ_le_inv k])⟩

end ChargeContinuity.D9
