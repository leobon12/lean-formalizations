import Mathlib.Probability.Moments.SubGaussian

/-! The two-sided Chernoff bound needed in (2.11). -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PositiveQMetric.Lit

/-- The two-sided deviation bound for a sub-Gaussian variable. Strict tails,
as in (2.11), follow by monotonicity of measure. -/
theorem measureReal_abs_ge_le_of_hasSubgaussianMGF
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → ℝ} {c : ℝ≥0} (hF : HasSubgaussianMGF F c P)
    {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | u ≤ |F ω|} ≤ 2 * Real.exp (-u ^ 2 / (2 * (c : ℝ))) := by
  have hpos := hF.measure_ge_le hu
  have hneg := hF.neg.measure_ge_le hu
  simp only [Pi.neg_apply] at hneg
  calc
    P.real {ω | u ≤ |F ω|} ≤
        P.real ({ω | u ≤ F ω} ∪ {ω | u ≤ -F ω}) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro ω hω
      change u ≤ |F ω| at hω
      rcases le_abs'.1 hω with hω | hω
      · exact Or.inr (by change u ≤ -F ω; linarith)
      · exact Or.inl hω
    _ ≤ P.real {ω | u ≤ F ω} + P.real {ω | u ≤ -F ω} :=
      measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-u ^ 2 / (2 * (c : ℝ))) := by linarith

end PositiveQMetric.Lit
