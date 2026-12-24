import ChargeContinuity.P7Fin

/-!
# `StP7`(b): the numbers

`τ = c₂δ₀` is the exponent of `StP2` at the fixed margin, `κ₀` the ratio `N/n`, `C₁₀N` the depth in `StP4`.
-/

set_option autoImplicit false
noncomputable section

namespace ChargeContinuity.P7

theorem rate_num {κ₀ c₄ τ c₇ r c₂' cl c₂ : ℝ} (h1 : 0 < κ₀) (h2 : 0 < c₄) (h3 : 0 < τ) (h4 : 0 < c₇) (h5 : 0 < r) (h6 : 0 < c₂') (h7 : 0 < cl) (h8 : 0 < c₂) :
    ∃ c : ℝ, 0 < c ∧ c ≤ κ₀ / 2 ∧ c ≤ c₄ ∧ 2 * c ≤ τ ∧ 2 * c ≤ c₇ ∧ c ≤ r ∧ c ≤ c₂' ∧ c ≤ cl ∧ c ≤ c₂ := by
  obtain ⟨x, hx, x1, x2⟩ : ∃ x : ℝ, 0 < x ∧ x ≤ κ₀ / 2 ∧ x ≤ c₄ := ⟨min (κ₀ / 2) c₄, by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨y, hy, y1, y2⟩ : ∃ x : ℝ, 0 < x ∧ x ≤ τ / 2 ∧ x ≤ c₇ / 2 := ⟨min (τ / 2) (c₇ / 2), by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨z, hz, z1, z2⟩ : ∃ x : ℝ, 0 < x ∧ x ≤ r ∧ x ≤ c₂' := ⟨min r c₂', by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨u, hu, u1, u2⟩ : ∃ x : ℝ, 0 < x ∧ x ≤ cl ∧ x ≤ c₂ := ⟨min cl c₂, by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨v, hv, v1, v2⟩ : ∃ v : ℝ, 0 < v ∧ v ≤ x ∧ v ≤ y := ⟨min x y, by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨t, ht, t1, t2⟩ : ∃ v : ℝ, 0 < v ∧ v ≤ z ∧ v ≤ u := ⟨min z u, by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨c, hc, a, b⟩ : ∃ v' : ℝ, 0 < v' ∧ v' ≤ v ∧ v' ≤ t := ⟨min v t, by positivity, min_le_left _ _, min_le_right _ _⟩
  exact ⟨c, hc, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- large `n` -/
theorem large_num {n₀ n : ℕ} {κ₀ τ F C₇ : ℝ} (hκ : 0 < κ₀) (hτ : 0 < τ) (hF : 0 < F) (hC : 0 < C₇) (h : n₀ + 1 + 6 / κ₀ + 2 * F / τ + C₇ ≤ (n : ℝ)) : (1 : ℝ) ≤ n ∧ n₀ ≤ n ∧ 6 ≤ κ₀ * n ∧ F ≤ τ * n / 2 ∧ C₇ / n ≤ 1 := by
  have m1 : 0 < 6 / κ₀ := by positivity
  have m2 : 0 < 2 * F / τ := by positivity
  have m3 : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
  have hn1 : (1 : ℝ) ≤ n := by linarith
  refine ⟨hn1, ?_, ?_, ?_, ?_⟩
  · have : (n₀ : ℝ) ≤ n := by linarith
    exact_mod_cast this
  · have h3 : 6 / κ₀ ≤ n := by linarith
    rwa [div_le_iff₀ hκ, mul_comm] at h3
  · have h3 : 2 * F / τ ≤ n := by linarith
    rw [div_le_iff₀ hτ] at h3
    linarith
  · rw [div_le_one (by linarith)]; linarith

theorem depth_num {C₁₀ κ₀ X N n : ℝ} (hC : 0 < C₁₀) (hn : 0 ≤ n) (h : C₁₀ * κ₀ ≤ X) (hN : N ≤ κ₀ * n) : C₁₀ * N ≤ X * n := by
  calc C₁₀ * N ≤ C₁₀ * (κ₀ * n) := mul_le_mul_of_nonneg_left hN hC.le
    _ = C₁₀ * κ₀ * n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h hn

/-- `4e^{-N} ≤ e^{-κ₀n/2}` -/
theorem near_num {κ₀ n N : ℝ} (h : 6 ≤ κ₀ * n) (hN : κ₀ * n - 1 ≤ N) : 4 * Real.exp (-N) ≤ Real.exp (-(κ₀ / 2 * n)) := by
  have h3 : (4 : ℝ) ≤ Real.exp 2 := by
    have h5 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h5]; nlinarith [Real.add_one_le_exp (1 : ℝ)]
  calc 4 * Real.exp (-N) ≤ Real.exp 2 * Real.exp (-N) := by gcongr
    _ = Real.exp (2 + -N) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- the probability -/
theorem prob_num {C₂ C₄ Cl C₇ X c₂ c₄ cl c₇ c κ₀ n N : ℝ} (h2 : 0 < C₂) (h4 : 0 < C₄) (hl : 0 < Cl) (h7 : 0 < C₇) (hX : 0 ≤ X) (hc₄ : 0 < c₄) (hn : 0 < n) (hN : κ₀ * n - 1 ≤ N) (k2 : c ≤ c₂) (k4 : c ≤ c₄ * κ₀) (kl : c ≤ cl) (k7 : c ≤ c₇) :
    C₂ * Real.exp (-(c₂ * n)) + C₄ * Real.exp (-(c₄ * N)) + Cl * Real.exp (-(cl * n)) + C₇ * Real.exp (-(c₇ * n)) ≤ (C₂ + C₄ * Real.exp c₄ + Cl + C₇ + X) * Real.exp (-(c * n)) := by
  have f4 : Real.exp (-(c₄ * N)) ≤ Real.exp c₄ * Real.exp (-(c * n)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 := mul_le_mul_of_nonneg_left hN hc₄.le
    have h5 := mul_le_mul_of_nonneg_right k4 hn.le
    linarith
  calc _ ≤ C₂ * Real.exp (-(c * n)) + C₄ * (Real.exp c₄ * Real.exp (-(c * n))) + Cl * Real.exp (-(c * n)) + C₇ * Real.exp (-(c * n)) := by gcongr
    _ = (C₂ + C₄ * Real.exp c₄ + Cl + C₇) * Real.exp (-(c * n)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

end ChargeContinuity.P7
