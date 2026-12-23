import PositiveQMetric.S05.InverseTail

/-!
# Real numbers in step 4 of the proof of Lemma 3.4 (`lem:invtail`)

The choice of `ℓ` (called `m` in the text) of order `2 log₂(v+2)`, and the exponents.
-/

set_option autoImplicit false
noncomputable section
open PositiveQMetric

namespace NonposCharge.Proofs

/-- The choice of the depth `ℓ` for a given `v`: all error terms are at most `C exp(-c v²/log(v+2))`, and `A (ℓ+1) ≤ v/2`. -/
theorem exists_depth (d ℓ₀ : ℕ) {ξ K CA cA : ℝ} (hξ : 0 < ξ) (hK : 0 < K) (hCA : 0 < CA) (hcA : 0 < cA) {A : ℝ} (hA : 0 ≤ A) :
    ∃ c C v₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 ≤ v₀ ∧ ∀ v : ℝ, v₀ ≤ v → ∃ ℓ : ℕ, ℓ₀ ≤ ℓ ∧ A * ((ℓ : ℝ) + 1) ≤ v / 2 ∧
      CA * Real.exp ((d : ℝ) * ℓ * Real.log 2 - cA * (2 : ℝ) ^ ℓ) + 2 * Real.exp (-(v / (2 * ξ)) ^ 2 / (2 * K * ((ℓ : ℝ) + 1))) ≤
        C * Real.exp (-c * v ^ 2 / Real.log (v + 2)) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ ℓ → 2 * Real.exp (-(v / (2 * ξ)) ^ 2 / (2 * K * (t + 1))) ≤ C * Real.exp (-c * v ^ 2 / Real.log (v + 2)) := by
  obtain ⟨K₁, hK₁, t₀, ht₀, hsplit⟩ := logarithmic_split_bounds ℓ₀
  obtain ⟨t₁, ht₁, hloss⟩ := logarithmic_split_loss_small ℓ₀ A (by norm_num : (0 : ℝ) < 1 / 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set a : ℝ := (d : ℝ) * Real.log 2 * K₁ with ha
  have ha0 : 0 ≤ a := by positivity
  set c₂ : ℝ := 1 / (8 * ξ ^ 2 * K * K₁) with hc₂
  have hc₂0 : 0 < c₂ := by positivity
  set c : ℝ := min c₂ (cA / 2) with hc
  have hc0 : 0 < c := lt_min hc₂0 (by positivity)
  refine ⟨c, CA * Real.exp (a ^ 2 / (2 * cA)) + 2, max t₀ t₁, hc0, by positivity, by linarith [le_max_left t₀ t₁], fun v hv => ?_⟩
  have hv0 : t₀ ≤ v := (le_max_left _ _).trans hv
  have hv1 : t₁ ≤ v := (le_max_right _ _).trans hv
  have hv2 : 2 ≤ v := ht₀.trans hv0
  obtain ⟨h1, h2⟩ := hsplit v hv0
  have h3 := hloss v hv1
  dsimp only at h3
  rw [abs_of_nonneg hA] at h3
  have hℓ₀ : ℓ₀ ≤ ⌈2 * (Real.log (v + 2) / Real.log 2)⌉₊ + ℓ₀ := by omega
  generalize ⌈2 * (Real.log (v + 2) / Real.log 2)⌉₊ + ℓ₀ = ℓ at h1 h2 h3 hℓ₀
  have hL1 : 1 ≤ Real.log (v + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hL : 0 < Real.log (v + 2) := one_pos.trans_le hL1
  set e := Real.exp (-c * v ^ 2 / Real.log (v + 2)) with he
  have he0 : 0 < e := Real.exp_pos _
  have hgauss : ∀ t : ℝ, 0 ≤ t → t ≤ ℓ → 2 * Real.exp (-(v / (2 * ξ)) ^ 2 / (2 * K * (t + 1))) ≤ 2 * e := fun t ht htℓ => by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
    have h4 : c * v ^ 2 / Real.log (v + 2) ≤ c₂ * v ^ 2 / Real.log (v + 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg v)) hL.le
    have h5 := tail_gauss_exponent (t := v) hξ hK hK₁ hL (by linarith : (0 : ℝ) < t + 1) (by linarith)
    rw [← hc₂] at h5
    rw [neg_div, neg_mul, neg_div]
    exact neg_le_neg (h4.trans h5)
  have hbad : CA * Real.exp ((d : ℝ) * ℓ * Real.log 2 - cA * (2 : ℝ) ^ ℓ) ≤ CA * Real.exp (a ^ 2 / (2 * cA)) * e := by
    rw [he, mul_assoc CA, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hCA.le
    have hdl : (d : ℝ) * ℓ * Real.log 2 ≤ a * (v + 2) := by
      have h0 : (0 : ℝ) ≤ d * Real.log 2 := by positivity
      have h4 := mul_le_mul_of_nonneg_left h1 h0
      have h5 : Real.log (v + 2) ≤ v + 2 := by linarith [Real.log_le_sub_one_of_pos (show 0 < v + 2 by linarith)]
      have h6 := mul_le_mul_of_nonneg_left h5 ha0
      rw [ha] at h6 ⊢
      linarith
    exact tail_badchain_exponent hcA (min_le_right _ _) hc0.le hL1 (by linarith) hdl h2
  refine ⟨ℓ, hℓ₀, by linarith, ?_, fun t ht htℓ => ?_⟩
  · have := hgauss ℓ (Nat.cast_nonneg ℓ) le_rfl
    linarith
  · have := hgauss t ht htℓ
    have h4 : 0 ≤ CA * Real.exp (a ^ 2 / (2 * cA)) * e := by positivity
    linarith

theorem two_rpow_eq_exp (x : ℝ) : (2 : ℝ) ^ x = Real.exp (Real.log 2 * x) := Real.rpow_def_of_pos two_pos x

/-- The deterministic loss for `ℓ ≤ t`. -/
theorem loss_deep {ξ K θ v l A : ℝ} (hξ : 0 < ξ) (hθ : 0 < θ) (hl : 0 ≤ l)
    (hA : ξ ^ 2 / 2 * Real.log 2 + Real.log 2 + |Real.log θ| + ξ * K ≤ A) (h : A * (l + 1) ≤ v / 2) :
    Real.exp (-v) * (2 : ℝ) ^ (ξ ^ 2 * l / 2) ≤ θ * (2 : ℝ) ^ (-l) * Real.exp (ξ * (-K * (l + 1) - v / (2 * ξ))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  nth_rewrite 1 [← Real.exp_log hθ]
  rw [two_rpow_eq_exp, two_rpow_eq_exp, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have e : ξ * (-K * (l + 1) - v / (2 * ξ)) = -(ξ * K * (l + 1)) - v / 2 := by field_simp
  rw [e]
  have h1 := mul_le_mul_of_nonneg_right hA (by linarith : 0 ≤ l + 1)
  have h2 := neg_abs_le (Real.log θ)
  have h3 := mul_nonneg (abs_nonneg (Real.log θ)) hl
  have h4 : 0 ≤ ξ ^ 2 / 2 * Real.log 2 := by positivity
  nlinarith

/-- The deterministic loss for `t < ℓ`. -/
theorem loss_shallow {ξ K ϱ a₀ v t l A : ℝ} (hξ : 0 < ξ) (hK : 0 ≤ K) (hϱ : 0 < ϱ) (ha₀ : 0 < a₀) (ht : 0 ≤ t) (htl : t ≤ l)
    (hA : ξ ^ 2 / 2 * Real.log 2 + |Real.log (a₀ / ϱ)| + ξ * K ≤ A) (h : A * (l + 1) ≤ v / 2) :
    Real.exp (-v) * ((2 : ℝ) ^ (ξ ^ 2 * t / 2) * a₀) ≤ ϱ * Real.exp (ξ * (-K * (t + 1) - v / (2 * ξ))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hB : 0 ≤ ξ ^ 2 / 2 * Real.log 2 + |Real.log (a₀ / ϱ)| + ξ * K := by positivity
  have h1 := (mul_le_mul_of_nonneg_left (by linarith : t + 1 ≤ l + 1) hB).trans (mul_le_mul_of_nonneg_right hA (by linarith : 0 ≤ l + 1))
  have h2 := le_abs_self (Real.log (a₀ / ϱ))
  have h3 := mul_nonneg (abs_nonneg (Real.log (a₀ / ϱ))) ht
  have h4 : 0 ≤ ξ ^ 2 / 2 * Real.log 2 := by positivity
  rw [Real.log_div ha₀.ne' hϱ.ne'] at h1 h2 h3
  have e : ξ * (-K * (t + 1) - v / (2 * ξ)) = -(ξ * K * (t + 1)) - v / 2 := by field_simp
  rw [e]
  calc Real.exp (-v) * ((2 : ℝ) ^ (ξ ^ 2 * t / 2) * a₀) = Real.exp (-v + (Real.log 2 * (ξ ^ 2 * t / 2) + Real.log a₀)) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log ha₀, two_rpow_eq_exp]
    _ ≤ Real.exp (Real.log ϱ + (-(ξ * K * (t + 1)) - v / 2)) := by
        rw [Real.exp_le_exp]
        nlinarith
    _ = _ := by rw [Real.exp_add, Real.exp_log hϱ]

end NonposCharge.Proofs
