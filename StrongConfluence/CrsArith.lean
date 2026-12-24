import Mathlib

/-!
# The lower bound for crossings, part 3: the numbers

`Λ = lg δ v = 1 + log(1/δ) + log(v+2)`, `rate c C δ v = C e^{CΛ - cv²/Λ}`: the form of the tail of the crossing cost which is uniform in the width `δ` of the shell; `v = log T`.
* `rate_shift`: after the factor `δ^M` it is below `C' e^{-mv}`, `C'` free of `δ`: this gives the moments `C_p δ^{-C_p}`.
* `rate_fixed`: for fixed `δ` it is below `C' e^{-c'v²/log v}`, `v ≥ e`: this is the tail of the crossing cost.
-/

set_option autoImplicit false
noncomputable section
open Real

namespace StrongConfluence.Crs

def lg (δ v : ℝ) : ℝ := 1 + log (1 / δ) + log (v + 2)

def rate (c C δ v : ℝ) : ℝ := C * exp (C * lg δ v - c * v ^ 2 / lg δ v)

variable {c c' C C' δ v : ℝ}

theorem log_inv_nonneg (hδ : 0 < δ) (h1 : δ ≤ 1) : 0 ≤ log (1 / δ) := log_nonneg (by rwa [le_div_iff₀ hδ, one_mul])

theorem one_le_lg (hδ : 0 < δ) (h1 : δ ≤ 1) (hv : 0 ≤ v) : 1 ≤ lg δ v := by
  have := log_inv_nonneg hδ h1; have := log_nonneg (show 1 ≤ v + 2 by linarith); unfold lg; linarith

theorem rate_nonneg (hC : 0 ≤ C) : 0 ≤ rate c C δ v := mul_nonneg hC (exp_pos _).le

theorem exp_le_aux {Λ Λ' : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (hΛ : 0 < Λ) (h : Λ ≤ Λ') : C * Λ - c * v ^ 2 / Λ ≤ C * Λ' - c * v ^ 2 / Λ' := by
  have h1 := mul_le_mul_of_nonneg_left h hC
  have h2 : c * v ^ 2 / Λ' ≤ c * v ^ 2 / Λ := div_le_div_of_nonneg_left (by positivity) hΛ h
  linarith

theorem rate_mono (hδ : 0 < δ) (h1 : δ ≤ 1) (hv : 0 ≤ v) (hc : c' ≤ c) (hC0 : 0 ≤ C) (hC : C ≤ C') : rate c C δ v ≤ rate c' C' δ v := by
  have hl := one_le_lg hδ h1 hv
  refine mul_le_mul hC (exp_le_exp.2 ?_) (exp_pos _).le (hC0.trans hC)
  have h2 := mul_le_mul_of_nonneg_right hC (zero_le_one.trans hl)
  have h3 : c' * v ^ 2 / lg δ v ≤ c * v ^ 2 / lg δ v := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg v)) (by linarith)
  linarith

/-- half of `v` -/
theorem rate_half (hδ : 0 < δ) (h1 : δ ≤ 1) (hv : 0 ≤ v) (hc : 0 ≤ c) (hC : 0 ≤ C) : rate c C δ (v / 2) ≤ rate (c / 4) C δ v := by
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hC
  have h2 : lg δ (v / 2) ≤ lg δ v := by unfold lg; have := log_le_log (by linarith) (show v / 2 + 2 ≤ v + 2 by linarith); linarith
  refine (exp_le_aux hc hC (by linarith [one_le_lg hδ h1 (show 0 ≤ v / 2 by linarith)]) h2).trans (le_of_eq ?_)
  ring

/-- a Gaussian tail is of this form -/
theorem gauss_le_rate (hδ : 0 < δ) (h1 : δ ≤ 1) (hv : 0 ≤ v) (hc : 0 ≤ c) (hC : 0 ≤ C) : C * exp (-c * v ^ 2) ≤ rate c C δ v := by
  have hl := one_le_lg hδ h1 hv
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hC
  have h2 : c * v ^ 2 / lg δ v ≤ c * v ^ 2 := div_le_self (by positivity) hl
  have h3 : 0 ≤ C * lg δ v := mul_nonneg hC (by linarith)
  linarith

theorem rate_add {c₁ c₂ C₁ C₂ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) (hv : 0 ≤ v) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) : rate c₁ C₁ δ v + rate c₂ C₂ δ v ≤ rate (min c₁ c₂) (C₁ + C₂) δ v := by
  have hl := one_le_lg hδ h1 hv
  have aux : ∀ {c C : ℝ}, 0 ≤ C → C ≤ C₁ + C₂ → min c₁ c₂ ≤ c → rate c C δ v ≤ C * exp ((C₁ + C₂) * lg δ v - min c₁ c₂ * v ^ 2 / lg δ v) := fun {c C} h h' h'' => by
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) h
    have h2 := mul_le_mul_of_nonneg_right h' (zero_le_one.trans hl)
    have h3 : min c₁ c₂ * v ^ 2 / lg δ v ≤ c * v ^ 2 / lg δ v := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h'' (sq_nonneg v)) (by linarith)
    linarith
  have e : rate (min c₁ c₂) (C₁ + C₂) δ v = C₁ * exp ((C₁ + C₂) * lg δ v - min c₁ c₂ * v ^ 2 / lg δ v) + C₂ * exp ((C₁ + C₂) * lg δ v - min c₁ c₂ * v ^ 2 / lg δ v) := add_mul _ _ _
  rw [e]
  exact add_le_add (aux hC₁ (by linarith) (min_le_left _ _)) (aux hC₂ (by linarith) (min_le_right _ _))

/-- `c v²/Λ ≥ 2mv - m²Λ/c` -/
theorem amgm {Λ m : ℝ} (hc : 0 < c) (hΛ : 0 < Λ) : 2 * m * v - m ^ 2 / c * Λ ≤ c * v ^ 2 / Λ := by
  rw [le_div_iff₀ hΛ]
  have e : c * v ^ 2 - (2 * m * v - m ^ 2 / c * Λ) * Λ = c * (v - m * Λ / c) ^ 2 := by field_simp; ring
  nlinarith [mul_nonneg hc.le (sq_nonneg (v - m * Λ / c))]

theorem rate_shift (hc : 0 < c) (hC : 0 < C) {m : ℝ} (hm : 0 < m) : ∃ M C' : ℝ, 0 < M ∧ 0 < C' ∧ ∀ δ v : ℝ, 0 < δ → δ ≤ 1 → 0 ≤ v → rate c C δ (v + M * (1 + log (1 / δ))) ≤ C' * exp (-m * v) := by
  set A : ℝ := m ^ 2 / c + C with hA
  have hA0 : 0 < A := by positivity
  set ε : ℝ := m / (2 * A) with hε
  have hε0 : 0 < ε := by positivity
  set E : ℝ := 2 * ε + |log ε| with hE
  refine ⟨1 / ε, C * exp (A * E), by positivity, by positivity, fun δ v hδ h1 hv => ?_⟩
  have hℓ := log_inv_nonneg hδ h1
  set v' : ℝ := v + 1 / ε * (1 + log (1 / δ)) with hv'
  have hℓv : 1 + log (1 / δ) ≤ ε * v' := by rw [hv', mul_add, ← mul_assoc, mul_one_div_cancel hε0.ne', one_mul]; linarith [mul_nonneg hε0.le hv]
  have hvv : v ≤ v' := by rw [hv']; have : 0 ≤ 1 / ε * (1 + log (1 / δ)) := by positivity
                          linarith
  have hv0 : 0 ≤ v' := hv.trans hvv
  have hlog : log (v' + 2) ≤ ε * v' + E := by
    have h2 := log_le_sub_one_of_pos (show 0 < ε * (v' + 2) by positivity)
    rw [log_mul hε0.ne' (by positivity)] at h2
    have := neg_abs_le (log ε)
    rw [hE]; linarith
  have hΛ : lg δ v' ≤ 2 * ε * v' + E := by unfold lg; linarith
  have hΛ0 : 0 < lg δ v' := by linarith [one_le_lg hδ h1 hv0]
  rw [rate, mul_assoc, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hC.le
  have h3 := amgm (v := v') (m := m) hc hΛ0
  have h4 := mul_le_mul_of_nonneg_left hΛ hA0.le
  have h5 : A * (2 * ε * v') = m * v' := by rw [hε]; field_simp
  have h6 := mul_le_mul_of_nonneg_left hvv hm.le
  have h7 : A * lg δ v' = m ^ 2 / c * lg δ v' + C * lg δ v' := by rw [hA]; ring
  linarith

theorem rate_fixed (hc : 0 < c) (hC : 0 < C) (hδ : 0 < δ) (h1 : δ ≤ 1) : ∃ c' C' : ℝ, 0 < c' ∧ 0 < C' ∧ ∀ v : ℝ, exp 1 ≤ v → rate c C δ v ≤ C' * exp (-c' * v ^ 2 / log v) := by
  have hℓ := log_inv_nonneg hδ h1
  set A : ℝ := 3 + log (1 / δ) with hA
  have hA0 : 0 < A := by positivity
  set c₀ : ℝ := c / A with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  refine ⟨c₀ / 2, C * exp ((4 * (C * A)) ^ 2 / (2 * c₀)), by positivity, by positivity, fun v hv => ?_⟩
  have he : 2 ≤ exp 1 := by have := add_one_le_exp (1 : ℝ); linarith
  have hv2 : 2 ≤ v := he.trans hv
  have hv0 : 0 < v := by linarith
  have hl1 : 1 ≤ log v := by rw [← log_exp 1]; exact log_le_log (exp_pos _) hv
  have hl0 : 0 < log v := by linarith
  have hΛ : lg δ v ≤ A * log v := by
    have h2 : log (v + 2) ≤ 2 * log v := by
      rw [← log_rpow hv0, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
      exact log_le_log (by positivity) (by push_cast; nlinarith)
    have h3 : 1 + log (1 / δ) ≤ (1 + log (1 / δ)) * log v := le_mul_of_one_le_right (by linarith) hl1
    unfold lg; rw [hA]; nlinarith
  have hΛ0 : 0 < lg δ v := by linarith [one_le_lg hδ h1 hv0.le]
  -- `log v ≤ 2 √v`
  have hsq : log v ^ 2 ≤ 4 * v := by
    have hs : 0 < √v := sqrt_pos.2 hv0
    have h2 := log_le_sub_one_of_pos hs
    rw [log_sqrt hv0.le] at h2
    have h3 : log v ≤ 2 * √v := by linarith
    have h4 := pow_le_pow_left₀ hl0.le h3 2
    rw [mul_pow, sq_sqrt hv0.le] at h4; linarith
  rw [rate, mul_assoc, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ((exp_le_aux hc.le hC.le hΛ0 hΛ).trans ?_)) hC.le
  have e1 : c * v ^ 2 / (A * log v) = c₀ * v ^ 2 / log v := by rw [hc₀]; field_simp
  have e2 : -(c₀ / 2) * v ^ 2 / log v = -(c₀ * v ^ 2 / log v) / 2 := by ring
  rw [e1, e2]
  set B : ℝ := (4 * (C * A)) ^ 2 / (2 * c₀) with hB
  have h5 : C * (A * log v) ≤ B + c₀ * v ^ 2 / log v / 2 := by
    have h6 : C * A * log v ^ 2 ≤ B * log v + c₀ * v ^ 2 / 2 := by
      have h7 : 4 * (C * A) * v ≤ B + c₀ * v ^ 2 / 2 := by
        have e : B + c₀ * v ^ 2 / 2 - 4 * (C * A) * v = c₀ / 2 * (v - 4 * (C * A) / c₀) ^ 2 := by rw [hB]; field_simp; ring
        nlinarith [mul_nonneg (half_pos hc₀0).le (sq_nonneg (v - 4 * (C * A) / c₀))]
      have h8 := mul_le_mul_of_nonneg_left hsq (mul_pos hC hA0).le
      have h9 : B ≤ B * log v := le_mul_of_one_le_right (by positivity) hl1
      linarith
    have h10 : c₀ * v ^ 2 / log v / 2 * log v = c₀ * v ^ 2 / 2 := by field_simp
    refine le_of_mul_le_mul_right ?_ hl0
    calc C * (A * log v) * log v = C * A * log v ^ 2 := by ring
      _ ≤ _ := h6
      _ = _ := by rw [add_mul, h10]
  linarith

end StrongConfluence.Crs
