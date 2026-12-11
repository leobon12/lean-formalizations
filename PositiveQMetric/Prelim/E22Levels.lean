import HigherDimLFPP.Exist.Quantile

/-! Fixed probability margins for the atom-safe coupling estimates. -/

set_option autoImplicit false
open scoped ENNReal

namespace PositiveQMetric

theorem e22_probability_margins {p : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ δ lo hi : ℝ≥0∞, 0 < δ ∧ δ < 1 ∧ 0 < lo ∧ lo < 1 ∧
      0 < hi ∧ hi < 1 ∧ p + (δ + δ) ≤ hi ∧ lo + (δ + δ) < p := by
  have hptop : p ≠ ⊤ := ne_of_lt (hp1.trans ENNReal.one_lt_top)
  let x := p.toReal
  have hx : 0 < x := ENNReal.toReal_pos hp0.ne' hptop
  have hx1 : x < 1 := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal hptop ENNReal.one_ne_top).mpr hp1
  let e := min x (1 - x) / 16
  have he : 0 < e := div_pos (lt_min hx (by linarith)) (by norm_num)
  have he₀ : e ≤ x / 16 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have he₁ : e ≤ (1 - x) / 16 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hp : ENNReal.ofReal x = p := ENNReal.ofReal_toReal hptop
  refine ⟨ENNReal.ofReal e, ENNReal.ofReal (x / 2), ENNReal.ofReal ((1 + x) / 2),
    by positivity, ?_, by positivity, ?_, by positivity, ?_, ?_, ?_⟩
  · exact (ENNReal.ofReal_lt_one).mpr (by linarith)
  · exact (ENNReal.ofReal_lt_one).mpr (by linarith)
  · exact (ENNReal.ofReal_lt_one).mpr (by linarith)
  · rw [← hp, ← ENNReal.ofReal_add he.le he.le,
      ← ENNReal.ofReal_add hx.le (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [← hp, ← ENNReal.ofReal_add he.le he.le,
      ← ENNReal.ofReal_add (by positivity : 0 ≤ x / 2) (by positivity)]
    exact (ENNReal.ofReal_lt_ofReal_iff hx).mpr (by linarith)

end PositiveQMetric

#print axioms PositiveQMetric.e22_probability_margins
