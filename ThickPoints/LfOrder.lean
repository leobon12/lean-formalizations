import ThickPoints.LfDefs

/-! Step L5a: from `λ > a` to all real `β`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ThickPoints.Lf

theorem AtMost.mono_left {D D' : ℕ → ℝ≥0∞} {c : ℝ} (h : AtMost D c) (hD : ∀ᶠ n in atTop, D' n ≤ D n) : AtMost D' c :=
  fun ε hε => by filter_upwards [h ε hε, hD] with n h1 h2 using h2.trans h1

theorem AtMost.mono_right {D : ℕ → ℝ≥0∞} {c c' : ℝ} (h : AtMost D c) (hc : c ≤ c') : AtMost D c' :=
  fun ε hε => by
    filter_upwards [h ε hε] with n h1
    refine h1.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    have : 0 ≤ bandTime n := mul_nonneg n.cast_nonneg (Real.log_nonneg one_le_two)
    gcongr

theorem tendsto_bandTime : Tendsto bandTime atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos one_lt_two)

/-- L5a, with the two inequalities only for all large `n` (depending on `β` and the rational `q`), and only for rational `q > a`. -/
theorem atMost_min {ξ a M : ℝ} {D : ℝ → ℕ → ℝ≥0∞} (hξ : 0 < ξ)
    (h1 : ∀ (β : ℝ) (q : ℚ), a < q → β ≤ q → ∀ᶠ n in atTop, D q n ≤ D β n ∧ D β n ≤ ENNReal.ofReal (Real.exp (ξ * (q - β) * (bandTime n + M))) * D q n)
    (h2 : ∀ (β : ℝ) (q : ℚ), a < q → (q : ℝ) ≤ β → ∀ᶠ n in atTop, D β n ≤ D q n)
    (h : ∀ q : ℚ, a < q → AtMost (D q) (-1 - ξ * a)) (β : ℝ) : AtMost (D β) (-1 - ξ * min a β) := by
  rcases lt_or_ge a β with hβ | hβ
  · obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hβ
    rw [min_eq_left hβ.le]
    exact (h q hq).mono_left (h2 β q hq hq'.le)
  · rw [min_eq_right hβ]
    intro ε hε
    have hδ : 0 < ε / (3 * ξ) := by positivity
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (lt_add_of_pos_right a hδ)
    have hqa : ξ * (q - a) ≤ ε / 3 := by
      have : (q : ℝ) - a ≤ ε / (3 * ξ) := by linarith
      calc ξ * (q - a) ≤ ξ * (ε / (3 * ξ)) := by gcongr
        _ = ε / 3 := by field_simp
    filter_upwards [h q hq (ε / 3) (by positivity), h1 β q hq (hβ.trans hq.le),
      tendsto_bandTime.eventually_ge_atTop (ξ * (q - β) * M / (ε / 3)), tendsto_bandTime.eventually_ge_atTop 0] with n g1 g2 g3 g4
    refine g2.2.trans ((mul_le_mul' le_rfl g1).trans ?_)
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    rw [div_le_iff₀ (by positivity)] at g3
    have g5 := mul_le_mul_of_nonneg_right hqa g4
    linarith

/-- **L5a.** -/
theorem main_L5a : StL5a := fun _ hξ h1 h2 β =>
  atMost_min hξ (fun β q _ hβ => .of_forall fun n => h1 β q n hβ) (fun β q _ hβ => .of_forall fun n => (h1 q β n hβ).1) h2 β

end ThickPoints.Lf
