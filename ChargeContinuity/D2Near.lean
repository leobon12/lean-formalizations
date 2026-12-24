import ChargeContinuity.SkelDDef

/-!
# `StD2`, part 4: the points of Lemma 4.1(c) near a regular point are regular, with a depth which does not depend on `k`
-/

set_option autoImplicit false
noncomputable section
open Set
open PositiveQMetric StrongConfluence
open ChargeContinuity.Skel

namespace ChargeContinuity.D2

variable {d : ℕ} {h : ℕ → Space d → ℝ}

/-- **Regular points near a regular point**: the depth `K₀` serves all `k ≥ K₀` -/
theorem reg_near {q δ δs m₀ Hx k₀ C₀ K₀ B' : ℝ} (hδ : m₀ ≤ δ) (hδs : m₀ ≤ δs) (hm : 0 < m₀) (hB : 0 ≤ B') (hk₀ : k₀ ≤ K₀) (hC₀ : C₀ ≤ K₀) {x y v : Space d}
    (hS : ∀ j : ℕ, K₀ ≤ j → ∀ z : Space d, ‖x - z‖ ≤ (j + 1) * msh j → |h j z - h j x| ≤ m₀ / 16 * j) (hreg : ∀ k : ℕ, k₀ ≤ k → h k x ≤ (q - δ) * (k * Real.log 2) + Hx) {k : ℕ} (hk : K₀ ≤ k) (hyx : ‖y - x‖ ≤ C₀ * msh k)
    (hvy : ‖v - y‖ ≤ msh k) (hv : ∀ l : ℕ, h (k + l) v ≤ h k y + m₀ / 16 * k + (q - δs) * (l * Real.log 2)) : ∀ i : ℕ, K₀ ≤ i → h i v ≤ (q - m₀ / 2) * (i * Real.log 2) + (Hx + B') := by
  intro i hi
  have hl2 := Real.log_two_gt_d9
  have hr := msh_pos k
  have hi0 := Nat.cast_nonneg (α := ℝ) i
  have hk0 := Nat.cast_nonneg (α := ℝ) k
  rcases le_total k i with h1 | h1
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h1
    have h2 := (abs_le.1 (hS k hk y (by
      rw [norm_sub_rev]; refine hyx.trans ?_; gcongr; linarith))).2
    have h3 := hreg k (hk₀.trans hk)
    have h4 := hv l
    have hl0 := Nat.cast_nonneg (α := ℝ) l
    have h5 : (q - δ) * (k * Real.log 2) ≤ (q - m₀) * (k * Real.log 2) := by gcongr
    have h6 : (q - δs) * (l * Real.log 2) ≤ (q - m₀) * (l * Real.log 2) := by gcongr
    have h7 : m₀ / 16 * k + m₀ / 16 * k ≤ m₀ / 2 * (((k + l : ℕ) : ℝ) * Real.log 2) := by
      push_cast
      have h8 : m₀ * (k * (1 / 2)) ≤ m₀ * ((k + l) * Real.log 2) := by gcongr <;> linarith
      have h9 : 0 ≤ m₀ * k := by positivity
      linarith
    have h8 : (q - m₀ / 2) * (((k + l : ℕ) : ℝ) * Real.log 2) = (q - m₀) * (k * Real.log 2) + (q - m₀) * (l * Real.log 2) + m₀ / 2 * (((k + l : ℕ) : ℝ) * Real.log 2) := by push_cast; ring
    rw [h8]; linarith
  · have hm1 : msh k ≤ msh i := pow_le_pow_of_le_one (by norm_num) (by norm_num) h1
    have h2 := (abs_le.1 (hS i hi v (by
      have h3 : ‖x - v‖ ≤ ‖y - x‖ + ‖v - y‖ := by rw [norm_sub_rev x v, show v - x = (y - x) + (v - y) by abel]; exact norm_add_le _ _
      calc ‖x - v‖ ≤ (C₀ + 1) * msh k := by linarith
        _ ≤ ((i : ℝ) + 1) * msh k := by gcongr; linarith
        _ ≤ _ := by gcongr))).2
    have h3 := hreg i (hk₀.trans hi)
    have h5 : (q - δ) * (i * Real.log 2) ≤ (q - m₀) * (i * Real.log 2) := by gcongr
    have h7 : m₀ / 16 * i ≤ m₀ / 2 * (i * Real.log 2) := by
      have h8 : m₀ * (i * (1 / 2)) ≤ m₀ * (i * Real.log 2) := by gcongr; linarith
      have h9 : 0 ≤ m₀ * i := by positivity
      linarith
    linarith

end ChargeContinuity.D2
