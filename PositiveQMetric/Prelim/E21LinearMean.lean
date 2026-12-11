import HigherDimLQGMetric.DGZ.FieldTails

/-! The existing sharp chaining constant is at most linear in the
logarithmic width when the box radius is a fixed multiple of the upper
cutoff. -/

set_option autoImplicit false

noncomputable section

open HigherDimLFPP

namespace PositiveQMetric

/-- Linear growth of `supMean` in a nonnegative logarithmic band width. -/
theorem supMean_le_linear (d : ℕ) (L : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {v : ℝ}, 0 ≤ v →
      SupB.supMean d L (v + 1) (d * (v + 1) + c) ≤ C * (v + 1) := by
  let A := Real.sqrt (2 * d)
  let B := Real.sqrt (2 * (1 + c)) +
    2 * Real.sqrt (Real.pi ^ 2 * (Real.sqrt (d : ℝ) ^ 2 * L) / 8) * Real.sqrt (d : ℝ)
  let D := Osc.blockConst d L (Real.sqrt (d : ℝ)) +
    2 * Real.sqrt (Real.pi ^ 2 * (Real.sqrt (d : ℝ) ^ 2 * L) / 8) * Real.sqrt (1 + c)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD : 0 ≤ D := add_nonneg
    (Osc.blockConst_nonneg d (Real.sqrt_nonneg _)) (by positivity)
  refine ⟨A + B + D + 1, by positivity, fun {v} hv => ?_⟩
  have h := HigherDimLQGMetric.DGZ.supMean_le_sharp d
    (L := L) (v := v + 1) (c₂ := c) (by linarith) hc
  change SupB.supMean d L (v + 1) (d * (v + 1) + c) ≤
    A * (v + 1) + B * Real.sqrt (v + 1) + D at h
  have hs : Real.sqrt (v + 1) ≤ v + 1 :=
    Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
  nlinarith [mul_le_mul_of_nonneg_left hs hB,
    mul_nonneg hv hD, Real.sqrt_nonneg (v + 1)]

end PositiveQMetric

#print axioms PositiveQMetric.supMean_le_linear
