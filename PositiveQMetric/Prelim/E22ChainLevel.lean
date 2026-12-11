import HigherDimLFPP.Exist.Quantile

/-! A fixed high quantile suffices for any fixed finite chain. -/

set_option autoImplicit false
open scoped ENNReal

namespace PositiveQMetric

theorem e22_chain_probability_level (J : ℕ) {p : ℝ≥0∞}
    (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ r : ℝ≥0∞, 0 < r ∧ r < 1 ∧ (J : ℝ≥0∞) * (1 - r) ≤ 1 - p := by
  have hptop : p ≠ ⊤ := ne_of_lt (hp1.trans ENNReal.one_lt_top)
  let x := p.toReal
  have hx : 0 < x := ENNReal.toReal_pos hp0.ne' hptop
  have hx1 : x < 1 := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal hptop ENNReal.one_ne_top).mpr hp1
  let e := (1 - x) / (2 * ((J : ℝ) + 1))
  have he : 0 < e := by dsimp [e]; positivity
  have heq : e * (2 * ((J : ℝ) + 1)) = 1 - x := by
    dsimp [e]
    field_simp
  have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hr0 : 0 < 1 - e := by nlinarith
  have hr1 : 1 - e < 1 := by linarith
  have hp : ENNReal.ofReal x = p := ENNReal.ofReal_toReal hptop
  refine ⟨ENNReal.ofReal (1 - e), by positivity, ENNReal.ofReal_lt_one.mpr hr1, ?_⟩
  rw [← hp, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hr0.le,
    ← ENNReal.ofReal_sub 1 hx.le, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul hJ]
  apply ENNReal.ofReal_le_ofReal
  nlinarith

end PositiveQMetric

#print axioms PositiveQMetric.e22_chain_probability_level
