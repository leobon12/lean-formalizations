import LQGMetric.Papers.DDDF.FieldExpTail

/-! Conversion of a shifted Gaussian upper tail to exponential moments.
This internal helper is used with Gaussian supremum tails proved from
kernel covariance bounds. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory

namespace PositiveQMetric

/-- A nonnegative random variable with a shifted Gaussian upper tail has
explicit exponential moments. -/
theorem exp_moment_of_gaussian_upper_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Ω → ℝ} (hS0 : ∀ ω, 0 ≤ S ω) (hSm : AEMeasurable S P)
    {M V u : ℝ} (hM : 0 ≤ M) (hV : 0 < V) (hu : 0 < u)
    (htail : ∀ t : ℝ, 0 ≤ t →
      P.real {ω | M + t ≤ S ω} ≤ 2 * Real.exp (-t ^ 2 / (2 * V))) :
    Integrable (fun ω => Real.exp (u * S ω)) P ∧
      ∫ ω, Real.exp (u * S ω) ∂P ≤
        (1 + 2 * u) * Real.exp (u * M + V * (u + 1) ^ 2 / 2) := by
  let B := 2 * u * Real.exp ((u + 1) * M + V * (u + 1) ^ 2 / 2)
  have hweighted : ∀ t, M < t →
      u * Real.exp (u * t) * P.real {ω | t ≤ S ω} ≤ B * Real.exp (-1 * t) := by
    intro t ht
    have hp := htail (t - M) (by linarith)
    simp only [add_sub_cancel] at hp
    have hquad : u * t + -(t - M) ^ 2 / (2 * V) ≤
        (u + 1) * M + V * (u + 1) ^ 2 / 2 - t := by
      have hid : ((u + 1) * M + V * (u + 1) ^ 2 / 2 - t) -
          (u * t + -(t - M) ^ 2 / (2 * V)) =
            (t - M - V * (u + 1)) ^ 2 / (2 * V) := by
        field_simp
        ring
      have hnonneg : 0 ≤ (t - M - V * (u + 1)) ^ 2 / (2 * V) := by positivity
      linarith
    calc
      _ ≤ u * Real.exp (u * t) * (2 * Real.exp (-(t - M) ^ 2 / (2 * V))) := by
        exact mul_le_mul_of_nonneg_left hp (by positivity)
      _ = 2 * u * Real.exp (u * t + -(t - M) ^ 2 / (2 * V)) := by
        rw [Real.exp_add]
        ring
      _ ≤ 2 * u * Real.exp ((u + 1) * M + V * (u + 1) ^ 2 / 2 - t) := by
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquad) (by positivity)
      _ = B * Real.exp (-1 * t) := by
        dsimp [B]
        symm
        rw [mul_assoc (2 * u), ← Real.exp_add]
        congr 1
        ring
  obtain ⟨hi, he⟩ := LQGMetric.DDDF.integral_exp_le_of_tail hS0 hSm hu hM
    (κ := 1) (by norm_num) (B := B) (by dsimp [B]; positivity) hweighted
  refine ⟨hi, he.trans ?_⟩
  have hB : B * Real.exp (-1 * M) / 1 =
      2 * u * Real.exp (u * M + V * (u + 1) ^ 2 / 2) := by
    dsimp [B]
    rw [div_one, mul_assoc (2 * u), ← Real.exp_add]
    congr 1
    ring
  rw [hB]
  have hle : Real.exp (u * M) ≤ Real.exp (u * M + V * (u + 1) ^ 2 / 2) := by
    apply Real.exp_le_exp.mpr
    have : 0 ≤ V * (u + 1) ^ 2 / 2 := by positivity
    linarith
  nlinarith

end PositiveQMetric

#print axioms PositiveQMetric.exp_moment_of_gaussian_upper_tail
