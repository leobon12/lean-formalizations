import HigherDimLQGMetric.DGZ.FieldTails

/-! An elementary bound on the existing chaining constant for a Gaussian
field of uniformly bounded point variance. -/

set_option autoImplicit false

noncomputable section

open HigherDimLFPP

namespace PositiveQMetric

/-- With bounded marginal variance, the band chaining constant on a fixed
box grows at most as the square root of the logarithmic cutoff. -/
theorem supMean_le_sqrt_log
    (d : ℕ) {L V R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : ℝ}, 0 < a → a ≤ 1 →
      SupB.supMean d L V (d * Real.log (2 * R / a + 1)) ≤
        C * Real.sqrt (Real.log (1 / a) + 1) := by
  let B := (d : ℝ) + d * Real.log (2 * R + 1) + 1
  have hB : 0 ≤ B := by
    have hlog : 0 ≤ Real.log (2 * R + 1) := Real.log_nonneg (by linarith)
    dsimp [B]
    positivity
  let A := 2 * Real.sqrt (V / 2) +
    2 * Real.sqrt (Real.pi ^ 2 * (Real.sqrt (d : ℝ) ^ 2 * L) / 8)
  let D := Osc.blockConst d L (Real.sqrt (d : ℝ))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hD : 0 ≤ D := Osc.blockConst_nonneg d (Real.sqrt_nonneg _)
  let C := A * Real.sqrt B + D + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun {a} ha ha1 => ?_⟩
  let v := Real.log (1 / a)
  have hv : 0 ≤ v := Real.log_nonneg ((one_le_div ha).mpr ha1)
  have hlog : Real.log (2 * R / a + 1) ≤ v + Real.log (2 * R + 1) := by
    simpa only [mul_one] using
      HigherDimLQGMetric.DGZ.log_two_mul_div_add_one_le ha ha1 hR
  have harg : 1 + (d : ℝ) * Real.log (2 * R / a + 1) ≤ B * (v + 1) := by
    have hlogR : 0 ≤ Real.log (2 * R + 1) := Real.log_nonneg (by linarith)
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hmul := mul_le_mul_of_nonneg_left hlog hd
    dsimp [B]
    nlinarith [mul_nonneg hv (mul_nonneg hd hlogR)]
  have hs : Real.sqrt (1 + (d : ℝ) * Real.log (2 * R / a + 1)) ≤
      Real.sqrt B * Real.sqrt (v + 1) := by
    rw [← Real.sqrt_mul hB]
    exact Real.sqrt_le_sqrt harg
  have hs1 : 1 ≤ Real.sqrt (v + 1) := Real.one_le_sqrt.mpr (by linarith)
  have hrewrite : SupB.supMean d L V (d * Real.log (2 * R / a + 1)) =
      A * Real.sqrt (1 + (d : ℝ) * Real.log (2 * R / a + 1)) + D := by
    dsimp [SupB.supMean, A, D]
    ring
  rw [hrewrite]
  change _ ≤ C * Real.sqrt (v + 1)
  dsimp [C]
  nlinarith [mul_le_mul_of_nonneg_left hs hA,
    mul_le_mul_of_nonneg_left hs1 hD, Real.sqrt_nonneg (v + 1)]

end PositiveQMetric

#print axioms PositiveQMetric.supMean_le_sqrt_log
