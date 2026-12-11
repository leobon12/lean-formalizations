import PositiveQMetric.Lit.ESLowEvent

/-!
# Bernstein low events and the mean estimate

SV-10.5, paper (10.5), text lines 2040–2049, PDF p. 38.
The strict deviation in (9.8) is evaluated at half the positive mean gap.
The probability-to-mean argument is reused from `Lit.ESLowEvent`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory

namespace PositiveQMetric

/-- SV-10.5 with precisely the stated ENNReal event bounds. -/
theorem s10_mean_le_of_bernstein_low_event
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {A C c c₀ m h : ℝ}
    (_hX : Integrable X μ) (hA : 0 < A) (hC : 1 ≤ C) (hc : 0 < c)
    (hc₀ : 0 ≤ c₀) (hm : 0 ≤ m)
    (htail : ∀ u : ℝ, 0 ≤ u →
      μ {ω | u < |X ω - ∫ v, X v ∂μ|} ≤
        ENNReal.ofReal (C * Real.exp (-c * u ^ 2 / (A + u))))
    (hlow : ENNReal.ofReal (Real.exp (-c₀ * m)) ≤ μ {ω | X ω ≤ h}) :
    (∫ ω, X ω ∂μ) ≤ h + 2 * Real.sqrt (A * (c₀ * m + Real.log C) / c) +
      2 * (c₀ * m + Real.log C) / c := by
  have hCr : 0 ≤ C := zero_le_one.trans hC
  have ht u hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top (htail u hu)
  have hl := ENNReal.toReal_mono (measure_ne_top μ _) hlow
  simp only [ENNReal.toReal_ofReal (mul_nonneg hCr (Real.exp_pos _).le)] at ht
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hl
  have hb := Lit.mean_le_of_bernstein_low_event
    (mul_nonneg hc₀ hm) hA hC hc ht
    (by simpa only [neg_mul, measureReal_def] using hl)
  have hs : A * ((c₀ * m + Real.log C) / c) = A * (c₀ * m + Real.log C) / c := by ring
  rw [hs] at hb
  convert hb using 1
  ring

/-- The low-event threshold used in (10.5) is uniform in the penalty
parameter: the deterministic logarithmic loss is just `log (L+2)`. -/
theorem s10_log_low_threshold {L x : ℝ} (hL : 0 ≤ L) (hx : 0 ≤ x) :
    Real.log (L + 2 * Real.exp x) ≤ x + Real.log (L + 2) := by
  have he : 1 ≤ Real.exp x := Real.one_le_exp hx
  have hpos : 0 < L + 2 * Real.exp x := by positivity
  calc
    Real.log (L + 2 * Real.exp x) ≤ Real.log ((L + 2) * Real.exp x) := by
      apply Real.log_le_log hpos
      nlinarith
    _ = x + Real.log (L + 2) := by
      rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp]
      ring

/-- The constant form of (10.5). The constant is chosen before all of
`X,s,m,λ,ε`, and in particular is independent of `λ`. -/
theorem s10_bernstein_mean_bound_uniform
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L c₀ C c : ℝ} (_hL : 0 ≤ L) (hc₀ : 0 ≤ c₀) (hC : 1 ≤ C) (hc : 0 < c) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (X : Ω → ℝ) (s m lam ε : ℝ),
      Integrable X μ → 0 < s + lam ^ 2 → 0 ≤ m →
      (∀ u : ℝ, 0 ≤ u →
        μ {ω | u < |X ω - ∫ v, X v ∂μ|} ≤
          ENNReal.ofReal (C * Real.exp (-c * u ^ 2 / (s + lam ^ 2 + u)))) →
      ENNReal.ofReal (Real.exp (-c₀ * m)) ≤
        μ {ω | X ω ≤ lam * ε * m + Real.log (L + 2)} →
      (∫ ω, X ω ∂μ) ≤ lam * ε * m +
        C₁ * Real.sqrt ((s + lam ^ 2) * (m + 1)) + C₁ * m + C₁ := by
  let D := (c₀ + Real.log C + 1) / c
  have hlog : 0 ≤ Real.log C := Real.log_nonneg hC
  have hD : 0 ≤ D := div_nonneg (by positivity) hc.le
  let C₁ := |Real.log (L + 2)| + 2 * D + 2 * Real.sqrt D + 1
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  refine ⟨C₁, hC₁, fun X s m lam ε hX hA hm htail hlow => ?_⟩
  have hb := s10_mean_le_of_bernstein_low_event hX hA hC hc hc₀ hm htail hlow
  let q := (c₀ * m + Real.log C) / c
  have hq : 0 ≤ q := div_nonneg (by positivity) hc.le
  have hqD : q ≤ D * (m + 1) := by
    dsimp [q, D]
    apply (div_le_iff₀ hc).mpr
    field_simp
    nlinarith [mul_nonneg hlog hm]
  have hs : Real.sqrt ((s + lam ^ 2) * q) ≤
      Real.sqrt D * Real.sqrt ((s + lam ^ 2) * (m + 1)) := by
    calc
      _ ≤ Real.sqrt ((s + lam ^ 2) * (D * (m + 1))) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hqD hA.le)
      _ = _ := by
        rw [show (s + lam ^ 2) * (D * (m + 1)) =
          D * ((s + lam ^ 2) * (m + 1)) by ring, Real.sqrt_mul hD]
  have hb' : (∫ ω, X ω ∂μ) ≤ lam * ε * m + Real.log (L + 2) +
      2 * q + 2 * (Real.sqrt D * Real.sqrt ((s + lam ^ 2) * (m + 1))) := by
    have heq : (s + lam ^ 2) * (c₀ * m + Real.log C) / c = (s + lam ^ 2) * q := by
      dsimp [q]; ring
    have hlin : 2 * (c₀ * m + Real.log C) / c = 2 * q := by dsimp [q]; ring
    rw [heq, hlin] at hb
    nlinarith
  have hcoeff : 2 * Real.sqrt D ≤ C₁ := by
    dsimp [C₁]; nlinarith [abs_nonneg (Real.log (L + 2))]
  have hlinear : 2 * D ≤ C₁ := by
    dsimp [C₁]; nlinarith [abs_nonneg (Real.log (L + 2)), Real.sqrt_nonneg D]
  have hconst : Real.log (L + 2) + 2 * D ≤ C₁ := by
    dsimp [C₁]
    nlinarith [le_abs_self (Real.log (L + 2)), Real.sqrt_nonneg D]
  have hsnonneg := Real.sqrt_nonneg ((s + lam ^ 2) * (m + 1))
  nlinarith [mul_le_mul_of_nonneg_right hcoeff hsnonneg,
    mul_le_mul_of_nonneg_right hlinear hm]

end PositiveQMetric

#print axioms PositiveQMetric.s10_mean_le_of_bernstein_low_event
#print axioms PositiveQMetric.s10_log_low_threshold
#print axioms PositiveQMetric.s10_bernstein_mean_bound_uniform
