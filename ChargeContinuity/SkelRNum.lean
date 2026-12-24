import ChargeContinuity.A1

/-!
# The numbers of `StR8`: `k`, `n` as functions of `x = 1/v`

`W` bounds all fixed constants and the reciprocals of the small ones; `Y = Φ₂(x)` bounds the data of the list (`1/b_v`, `1/lam`, `M_v`, `|𝓛|`); `y = WYx`. `k ~ 4W⁴Y`, `n ≥ T(y)`, `T ∈ 𝒯`. `exists_numbers` lists what the proof of Proposition 7.1 asks of `k` and `n`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace ChargeContinuity.SkelR.Num
open A1 (InT)

theorem half_le_two_rpow (x : ℝ) : x / 2 ≤ (2 : ℝ) ^ x := by
  rcases le_or_gt x 0 with h | h
  · exact (by linarith : x / 2 ≤ 0).trans (Real.rpow_nonneg (by norm_num) x)
  · rw [Real.rpow_def_of_pos (by norm_num)]
    have h1 := Real.add_one_le_exp (Real.log 2 * x)
    have h2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h2
    nlinarith

theorem small {H c : ℝ} {n : ℕ} (hc : 0 < c) (h : 2 * H / c ≤ n) : H * (2 : ℝ) ^ (-(c * n)) ≤ 1 := by
  have h1 := half_le_two_rpow (c * n)
  rw [Real.rpow_neg (by norm_num), mul_inv_le_iff₀ (by positivity), one_mul]
  rw [div_le_iff₀ hc] at h
  linarith

/-- `(1+n)^m 2^{-n} ≤ 2 exp(4m²) 2^{-n/2}` -/
theorem poly_le {m : ℕ} (hm : 1 ≤ m) (n : ℕ) : (1 + (n : ℝ)) ^ m * (2 : ℝ) ^ (-(n : ℝ)) ≤ 2 * Real.exp (4 * m * m) * (2 : ℝ) ^ (-(1 / 2 * n : ℝ)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h1 : 1 + (n : ℝ) ≤ 4 * m * (2 : ℝ) ^ ((1 + n) / (2 * m) : ℝ) := by
    have := half_le_two_rpow ((1 + n) / (2 * m) : ℝ)
    calc 1 + (n : ℝ) = 4 * m * ((1 + n) / (2 * m) / 2) := by field_simp; ring
      _ ≤ _ := by gcongr
  have h3 : ((2 : ℝ) ^ ((1 + n) / (2 * m) : ℝ)) ^ m = (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 * n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2.le, ← Real.rpow_add h2]; congr 1; field_simp
  have h4 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one _
  have h5 : (4 * (m : ℝ)) ^ m ≤ Real.exp (4 * m * m) := by
    rw [show (4 * m * m : ℝ) = m * (4 * m) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (4 * m : ℝ)]) m
  calc (1 + (n : ℝ)) ^ m * (2 : ℝ) ^ (-(n : ℝ)) ≤ (4 * m * (2 : ℝ) ^ ((1 + n) / (2 * m) : ℝ)) ^ m * (2 : ℝ) ^ (-(n : ℝ)) := by gcongr
    _ = (4 * m : ℝ) ^ m * ((2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 * n : ℝ)) * (2 : ℝ) ^ (-(n : ℝ)) := by rw [mul_pow, h3]
    _ ≤ Real.exp (4 * m * m) * (2 * (2 : ℝ) ^ (1 / 2 * n : ℝ)) * (2 : ℝ) ^ (-(n : ℝ)) := by gcongr
    _ = 2 * Real.exp (4 * m * m) * ((2 : ℝ) ^ (1 / 2 * n : ℝ) * (2 : ℝ) ^ (-(n : ℝ))) := by ring
    _ = _ := by rw [← Real.rpow_add h2]; congr 2; ring

theorem pow_le_exp {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : a ^ k ≤ Real.exp (k * a) := by
  rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ ha (by linarith [Real.add_one_le_exp a]) k

/-- **The probability of a large count is small**, summed over the pairs and the bins. `y ≥ 1`, `k ≤ 6y⁴`, `n ≥ 16y³ exp(2592 y¹²)`. -/
theorem total_le {W y C₁ C₂ c₁ D₂ E G : ℝ} {k n : ℕ} (hW : 1 ≤ W) (hWy : W ≤ y) (hk : 1 ≤ k) (hky : (k : ℝ) ≤ 6 * y ^ 4) (h1' : C₁ ≤ W) (h2 : 0 ≤ C₂) (h2' : C₂ ≤ W) (h3 : 1 / W ≤ c₁)
    (hE : 0 ≤ E) (hE' : E ≤ Real.exp (y ^ 2 * k ^ 2)) (hG : 0 ≤ G) (hG' : G ≤ 4 * y ^ 4 * k) (hn : 16 * y ^ 3 * Real.exp (2592 * y ^ 12) ≤ n) :
    C₁ * (2 : ℝ) ^ (D₂ * n) * (C₂ * (1 + n) ^ 2) * (((c₁ / (1 + n) ^ 2 / (2 * k)) ^ k / 2)⁻¹ * ((k + 1) * (E * G ^ k * (2 : ℝ) ^ (-((D₂ + 1) * n))))) ≤ 1 / W := by
  have hW0 : 0 < W := by linarith
  have hy : 1 ≤ y := hW.trans hWy
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hc : 0 < c₁ := lt_of_lt_of_le (by positivity) h3
  have h20 : (0 : ℝ) < 2 := by norm_num
  have e1 : (2 : ℝ) ^ (D₂ * n) * (2 : ℝ) ^ (-((D₂ + 1) * n)) = (2 : ℝ) ^ (-(n : ℝ)) := by rw [← Real.rpow_add h20]; congr 1; ring
  have e2 : ((c₁ / (1 + n) ^ 2 / (2 * k)) ^ k / 2)⁻¹ = 2 * (2 * k * (1 / c₁)) ^ k * ((1 + (n : ℝ)) ^ (2 * k)) := by
    rw [inv_div, pow_mul, mul_assoc, ← mul_pow, div_eq_mul_inv, ← inv_pow]; congr 2; field_simp
  have hc' : 1 / c₁ ≤ W := by rw [div_le_iff₀ hc]; rw [div_le_iff₀ hW0] at h3; linarith
  have f1 : (2 * k * (1 / c₁)) ^ k ≤ Real.exp (2 * y ^ 4 * k ^ 2) := by
    refine (pow_le_exp (by positivity) k).trans (Real.exp_le_exp.2 ?_)
    have : 1 / c₁ ≤ y ^ 4 := (hc'.trans hWy).trans (le_self_pow₀ hy (by norm_num))
    calc (k : ℝ) * (2 * k * (1 / c₁)) = 2 * (1 / c₁) * k ^ 2 := by ring
      _ ≤ _ := by gcongr
  have f2 : (k : ℝ) + 1 ≤ Real.exp (y ^ 4 * k ^ 2) := by
    refine (Real.add_one_le_exp (k : ℝ)).trans (Real.exp_le_exp.2 ?_)
    have h4 : (1 : ℝ) ≤ y ^ 4 := one_le_pow₀ hy
    nlinarith
  have f3 : G ^ k ≤ Real.exp (4 * y ^ 4 * k ^ 2) := by
    refine (pow_le_exp hG k).trans (Real.exp_le_exp.2 ?_)
    calc (k : ℝ) * G ≤ k * (4 * y ^ 4 * k) := by gcongr
      _ = _ := by ring
  have f4 : E ≤ Real.exp (y ^ 4 * k ^ 2) := hE'.trans (Real.exp_le_exp.2 (by gcongr; norm_num))
  have f5 : (1 + (n : ℝ)) ^ (2 * k + 2) * (2 : ℝ) ^ (-(n : ℝ)) ≤ 2 * Real.exp (64 * y ^ 4 * k ^ 2) * (2 : ℝ) ^ (-(1 / 2 * n : ℝ)) := by
    refine (poly_le (by omega) n).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)) (by positivity))
    push_cast
    have h4 : (1 : ℝ) ≤ y ^ 4 := one_le_pow₀ hy
    have h5 : (2 * (k : ℝ) + 2) ≤ 4 * k := by linarith
    calc 4 * (2 * (k : ℝ) + 2) * (2 * k + 2) ≤ 4 * (4 * k) * (4 * k) := by gcongr
      _ = 64 * 1 * k ^ 2 := by ring
      _ ≤ _ := by gcongr
  have f6 : Real.exp (72 * y ^ 4 * k ^ 2) ≤ Real.exp (2592 * y ^ 12) := by
    refine Real.exp_le_exp.2 ?_
    calc 72 * y ^ 4 * (k : ℝ) ^ 2 ≤ 72 * y ^ 4 * (6 * y ^ 4) ^ 2 := by gcongr
      _ = _ := by ring
  have f7 := small (H := 4 * y ^ 3 * Real.exp (2592 * y ^ 12)) (c := 1 / 2) (n := n) (by norm_num) (by linarith)
  calc C₁ * (2 : ℝ) ^ (D₂ * n) * (C₂ * (1 + n) ^ 2) * (((c₁ / (1 + n) ^ 2 / (2 * k)) ^ k / 2)⁻¹ * ((k + 1) * (E * G ^ k * (2 : ℝ) ^ (-((D₂ + 1) * n)))))
      = C₁ * C₂ * 2 * ((2 * k * (1 / c₁)) ^ k * (k + 1) * E * G ^ k) * ((1 + (n : ℝ)) ^ (2 * k + 2) * ((2 : ℝ) ^ (D₂ * n) * (2 : ℝ) ^ (-((D₂ + 1) * n)))) := by rw [e2, pow_add]; ring
    _ ≤ y * y * 2 * (Real.exp (2 * y ^ 4 * k ^ 2) * Real.exp (y ^ 4 * k ^ 2) * Real.exp (y ^ 4 * k ^ 2) * Real.exp (4 * y ^ 4 * k ^ 2)) * (2 * Real.exp (64 * y ^ 4 * k ^ 2) * (2 : ℝ) ^ (-(1 / 2 * n : ℝ))) := by
        rw [e1]; gcongr <;> linarith
    _ = 4 * y ^ 2 * Real.exp (72 * y ^ 4 * k ^ 2) * (2 : ℝ) ^ (-(1 / 2 * n : ℝ)) := by
        rw [show 72 * y ^ 4 * (k : ℝ) ^ 2 = 2 * y ^ 4 * k ^ 2 + y ^ 4 * k ^ 2 + y ^ 4 * k ^ 2 + 4 * y ^ 4 * k ^ 2 + 64 * y ^ 4 * k ^ 2 by ring]
        simp only [Real.exp_add]; ring
    _ ≤ 1 / W := by
        rw [le_div_iff₀ hW0]
        calc 4 * y ^ 2 * Real.exp (72 * y ^ 4 * k ^ 2) * (2 : ℝ) ^ (-(1 / 2 * n : ℝ)) * W ≤ 4 * y ^ 2 * Real.exp (2592 * y ^ 12) * (2 : ℝ) ^ (-(1 / 2 * n : ℝ)) * y := by gcongr
          _ = 4 * y ^ 3 * Real.exp (2592 * y ^ 12) * (2 : ℝ) ^ (-(1 / 2 * n : ℝ)) := by ring
          _ ≤ 1 := f7

/-- **`k` and `n`.** All constants are fixed before `Ψ`; `x` stands for `1/v`. -/
theorem exists_numbers {W : ℝ} (hW : 1 ≤ W) {Φ₂ Φ₃ : ℝ → ℝ} (h2 : InT Φ₂) (h3 : InT Φ₃) : ∃ Ψ : ℝ → ℝ, InT Ψ ∧ ∀ x : ℝ, 1 ≤ x → ∃ k n : ℕ, 1 ≤ k ∧ (n : ℝ) ≤ Ψ x ∧ 10 ≤ n ∧ W ≤ n ∧ Φ₃ k ≤ n ∧
    4 * W ^ 4 * Φ₂ x ≤ k ∧ (k : ℝ) ≤ 6 * (W * Φ₂ x * x) ^ 4 ∧ W ^ 3 ≤ n ∧ 4 * W ^ 2 * Φ₂ x * k ≤ n ∧ 16 * W ^ 3 * x * Φ₂ x ≤ n ∧ 16 * (W * Φ₂ x * x) ^ 3 * Real.exp (2592 * (W * Φ₂ x * x) ^ 12) ≤ n := by
  have hy : InT fun x => W * Φ₂ x * x := (h2.const_mul hW).mul InT.id
  let T : ℝ → ℝ := fun y => 10 + y ^ 3 + Φ₃ (6 * y ^ 4) + 24 * y ^ 6 + 16 * y ^ 3 + 16 * y ^ 3 * Real.exp (2592 * y ^ 12) + 1
  have hT : InT T := by
    have p : ∀ j : ℕ, InT fun y : ℝ => y ^ j := fun j => InT.id.pow j
    exact ((((((InT.const (by norm_num)).add (p 3)).add (h3.comp ((p 4).const_mul (by norm_num)))).add ((p 6).const_mul (by norm_num))).add ((p 3).const_mul (by norm_num))).add
      (((p 3).const_mul (by norm_num)).mul ((p 12).const_mul (by norm_num)).exp)).add (InT.const le_rfl)
  refine ⟨fun x => T (W * Φ₂ x * x), hT.comp hy, fun x hx => ?_⟩
  set Y := Φ₂ x with hY
  have hY1 : 1 ≤ Y := h2.one_le x hx
  set y := W * Y * x with hyd
  have hW0 : 0 < W := by linarith
  have hY0 : 0 < Y := by linarith
  have hx0 : 0 < x := by linarith
  have hWY : W * Y ≤ y := le_mul_of_one_le_right (by positivity) hx
  have hWy : W ≤ y := (le_mul_of_one_le_right hW0.le hY1).trans hWY
  have hy1 : 1 ≤ y := hW.trans hWy
  have hYy : Y ≤ y := (le_mul_of_one_le_left hY0.le hW).trans hWY
  have hy0 : 0 < y := by linarith
  have a4 : 4 * W ^ 4 * Y ≤ 4 * y ^ 4 := by
    calc 4 * W ^ 4 * Y ≤ 4 * W ^ 4 * Y ^ 4 := by gcongr; exact le_self_pow₀ hY1 (by norm_num)
      _ = 4 * (W * Y) ^ 4 := by ring
      _ ≤ _ := by gcongr
  obtain ⟨k, hk1, hk2, hk3⟩ : ∃ k : ℕ, 1 ≤ k ∧ 4 * W ^ 4 * Y ≤ k ∧ (k : ℝ) ≤ 6 * y ^ 4 := by
    refine ⟨⌈4 * W ^ 4 * Y⌉₊ + 1, by omega, ?_, ?_⟩
    · push_cast; linarith [Nat.le_ceil (4 * W ^ 4 * Y)]
    · push_cast
      linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * W ^ 4 * Y)), one_le_pow₀ hy1 (n := 4)]
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have t3 : 0 < y ^ 3 := by positivity
  have t6 : 0 < y ^ 6 := by positivity
  have tΦ : 0 < Φ₃ (6 * y ^ 4) := h3.pos (by linarith [one_le_pow₀ hy1 (n := 4)])
  have tE : 0 < 16 * y ^ 3 * Real.exp (2592 * y ^ 12) := by positivity
  obtain ⟨n, hn1, hn2⟩ : ∃ n : ℕ, T y - 1 ≤ n ∧ (n : ℝ) ≤ T y := by
    have hTy : T y = 10 + y ^ 3 + Φ₃ (6 * y ^ 4) + 24 * y ^ 6 + 16 * y ^ 3 + 16 * y ^ 3 * Real.exp (2592 * y ^ 12) + 1 := rfl
    exact ⟨⌈T y - 1⌉₊, Nat.le_ceil _, by linarith [Nat.ceil_lt_add_one (by rw [hTy]; linarith : 0 ≤ T y - 1)]⟩
  have hn3 : 10 + y ^ 3 + Φ₃ (6 * y ^ 4) + 24 * y ^ 6 + 16 * y ^ 3 + 16 * y ^ 3 * Real.exp (2592 * y ^ 12) ≤ n := by
    have hTy : T y = 10 + y ^ 3 + Φ₃ (6 * y ^ 4) + 24 * y ^ 6 + 16 * y ^ 3 + 16 * y ^ 3 * Real.exp (2592 * y ^ 12) + 1 := rfl
    linarith
  have b3 : W ^ 3 ≤ y ^ 3 := by gcongr
  refine ⟨k, n, hk1, hn2, ?_, ?_, ?_, hk2, hk3, by linarith, ?_, ?_, by linarith⟩
  · have : (10 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  · linarith [le_self_pow₀ hW (n := 3) (by norm_num)]
  · linarith [h3.le_of_le hk0 hk3]
  · have : 4 * W ^ 2 * Y * k ≤ 24 * y ^ 6 := by
      calc 4 * W ^ 2 * Y * k ≤ 4 * W ^ 2 * Y ^ 2 * (6 * y ^ 4) := by gcongr; exact le_self_pow₀ hY1 (by norm_num)
        _ = 24 * (W * Y) ^ 2 * y ^ 4 := by ring
        _ ≤ 24 * y ^ 2 * y ^ 4 := by gcongr
        _ = _ := by ring
    linarith
  · have : 16 * W ^ 3 * x * Y ≤ 16 * y ^ 3 := by
      calc 16 * W ^ 3 * x * Y ≤ 16 * W ^ 3 * x ^ 3 * Y ^ 3 := by gcongr <;> exact le_self_pow₀ (by assumption) (by norm_num)
        _ = _ := by rw [hyd]; ring
    linarith

end ChargeContinuity.SkelR.Num
