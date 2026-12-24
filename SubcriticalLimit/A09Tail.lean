import SubcriticalLimit.A09Band

/-!
# Exponential tails of `Er` of every order, from the tail of `Jd`

`er_tail` takes the tail of `Jd` at one configuration (the conclusion of `StA03`) as a hypothesis; the constant depends on `κ`, `K'`, the constants `c`, `C₀` of `StA03` and on `(d, K)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge
open SubcriticalLimit.Skel
open scoped NNReal ENNReal

namespace SubcriticalLimit.A09

theorem sq_le_four_mul_two_pow (j : ℕ) : ((j : ℝ) + 1) ^ 2 ≤ 4 * 2 ^ j := by
  have h : (j + 1) ^ 2 ≤ 4 * 2 ^ j := by
    induction j with
    | zero => norm_num
    | succ k ih =>
      rcases Nat.lt_or_ge k 2 with hk | hk
      · interval_cases k <;> norm_num
      · rw [pow_succ 2 k]; nlinarith
  exact_mod_cast h

/-- doubly exponential is smaller than every exponential -/
theorem double_exp_le {c C₀ κ₁ K' : ℝ} (hc : 0 < c) (hC₀ : 0 < C₀) (hκ₁ : 0 < κ₁) {v : ℝ} (hv : 0 ≤ v) {j : ℕ} (hj : κ₁ * v < j + 1) :
    C₀ * Real.exp (-(c * 2 ^ j)) ≤ C₀ * Real.exp (K' ^ 2 / (c * κ₁ ^ 2)) * Real.exp (-(K' * v)) := by
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₀.le
  have h1 : (κ₁ * v) ^ 2 ≤ 4 * 2 ^ j := (pow_le_pow_left₀ (by positivity) hj.le 2).trans (sq_le_four_mul_two_pow j)
  have h2 := mul_le_mul_of_nonneg_left h1 hc.le
  have ha : 0 < c * κ₁ ^ 2 := by positivity
  have h3 : K' * v ≤ K' ^ 2 / (c * κ₁ ^ 2) + (c * κ₁ ^ 2) * v ^ 2 / 4 := by
    have h4 : K' ^ 2 / (c * κ₁ ^ 2) * (c * κ₁ ^ 2) = K' ^ 2 := div_mul_cancel₀ _ ha.ne'
    set q := K' ^ 2 / (c * κ₁ ^ 2)
    set a := c * κ₁ ^ 2
    have h5 : 0 ≤ (K' - a * v / 2) ^ 2 := sq_nonneg _
    have h6 : a * (K' * v) ≤ a * (q + a * v ^ 2 / 4) := by nlinarith
    exact le_of_mul_le_mul_left h6 ha
  nlinarith

variable {d : ℕ} [NeZero d]

/-- **The tail of `Er`.** -/
theorem er_tail (K : NoiseKernel d) {c C₀ κ K' : ℝ} (hc : 0 < c) (hC₀ : 0 < C₀) (hκ : 0 < κ) (hK' : 0 < K') : ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (Λ : Set ℝ) (D : ℝ → Distribution d → LSCMetric (Space d)) (A : ℝ) (n : ℕ) (z : Space d),
      (∀ j : ℕ, P {ω | ¬ Jok S D Λ A n z j ω} ≤ ENNReal.ofReal (C₀ * Real.exp (-(c * 2 ^ j)))) →
        ∀ v : ℝ, 0 ≤ v → P {ω | ENNReal.ofReal (κ * v) < Er S D Λ A n z ω} ≤ ENNReal.ofReal (C * Real.exp (-(K' * v))) := by
  obtain ⟨E, hE, hdS⟩ := dS_tail K (u := 2 * (K' + 1) / κ) (by positivity)
  set κ₁ : ℝ := min (κ / 2) (1 / (1 + E)) with hκ₁
  have hκ₁0 : 0 < κ₁ := lt_min (by positivity) (by positivity)
  have hκ₁1 : κ₁ ≤ κ / 2 := min_le_left _ _
  have hκ₁2 : (1 + E) * κ₁ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (min_le_right (κ / 2) (1 / (1 + E))) (by positivity : 0 ≤ 1 + E)
    rwa [mul_one_div_cancel (by positivity)] at this
  refine ⟨C₀ * Real.exp (K' ^ 2 / (c * κ₁ ^ 2)) + Real.exp (2 * E), by positivity, fun {Ω _ P} S Λ D A n z hJ v hv => ?_⟩
  set j : ℕ := ⌊κ₁ * v⌋₊ with hj
  have hj1 : (j : ℝ) ≤ κ₁ * v := Nat.floor_le (by positivity)
  have hj2 : κ₁ * v < j + 1 := Nat.lt_floor_add_one _
  have hsub : {ω | ENNReal.ofReal (κ * v) < Er S D Λ A n z ω} ⊆ {ω | ¬ Jok S D Λ A n z j ω} ∪ {ω | ENNReal.ofReal (κ * v / 2) < dS S j n z ω} := by
    intro ω hω
    by_cases h : Jok S D Λ A n z j ω
    · refine Or.inr ?_
      change ENNReal.ofReal (κ * v) < Er S D Λ A n z ω at hω
      change ENNReal.ofReal (κ * v / 2) < dS S j n z ω
      by_contra hc'
      rw [er_eq ⟨j, h⟩] at hω
      refine absurd hω (not_lt.2 ?_)
      have h1 : (Jd S D Λ A n z ω : ℝ≥0∞) ≤ ENNReal.ofReal (κ * v / 2) := by
        rw [← ENNReal.ofReal_natCast]
        refine ENNReal.ofReal_le_ofReal (le_trans (by exact_mod_cast jd_le h) (hj1.trans ?_))
        nlinarith
      have h2 : dS S (Jd S D Λ A n z ω) n z ω ≤ ENNReal.ofReal (κ * v / 2) :=
        (biSup_mono fun _ hi => le_trans hi (jd_le h)).trans (not_lt.1 hc')
      refine (add_le_add h1 h2).trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    · exact Or.inl h
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add ((hJ j).trans (ENNReal.ofReal_le_ofReal (double_exp_le hc hC₀ hκ₁0 hv hj2)))
    ((hdS S j n z (κ * v / 2) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_))
  have h1 : (j : ℝ) + 1 ≤ Real.exp j := Real.add_one_le_exp _
  refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h2 : 2 * (K' + 1) / κ * (κ * v / 2) = (K' + 1) * v := by field_simp
  have h3 : (1 + E) * j ≤ v := by
    have := mul_le_mul_of_nonneg_left hj1 (by positivity : 0 ≤ 1 + E)
    nlinarith
  rw [h2]
  nlinarith

end SubcriticalLimit.A09
