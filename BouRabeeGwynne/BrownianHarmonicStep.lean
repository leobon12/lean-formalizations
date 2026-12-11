import BouRabeeGwynne.BrownianTaylorBound
import BouRabeeGwynne.HessianTaylorRemainder

/-!
# Uniform one-step Brownian error for actual harmonic functions

The error follows from the actual C² Taylor remainder and Gaussian moments.
Compact support is the analytic cutoff used before the stopped limit, not an
assumption that the resulting Brownian process is already a martingale.
-/

open MeasureTheory ProbabilityTheory InnerProductSpace Laplacian
open scoped NNReal ENNReal
namespace BouRabeeGwynne

theorem standardBrownianLaw_uniform_harmonic_step_bound {d : ℕ}
    {μ : Measure (BrownianPath d)} (hμ : IsStandardBrownianLaw μ)
    {f : Euc d → ℝ} (hf : ContDiff ℝ 2 f) (hsupp : HasCompactSupport f)
    {U : Set (Euc d)} (hh : IsHarmonicOn f U) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ (t : ℝ≥0) (x : Euc d), x ∈ U →
      |(∫ ω, f (x + ω t) ∂μ) - f x| ≤ ε * (d : ℝ) * (t : ℝ) + C * (t : ℝ) ^ 2 := by
  obtain ⟨C, hC, hR⟩ := uniform_taylor_remainder_of_contDiff_compactSupport hf hsupp hε
  refine ⟨C * (3 * (d : ℝ) ^ 2), by positivity, fun t x hx ↦ ?_⟩
  have h := standardBrownianLaw_taylor_expectation_bound hμ t hf.continuous x hε.le hC (hR x)
  rw [hh.laplacian_eq_zero hx, mul_zero, sub_zero] at h
  exact h.trans_eq (by ring)

/-- The generator error is uniformly o(t) throughout the harmonic region. -/
theorem standardBrownianLaw_uniform_harmonic_step_small {d : ℕ}
    {μ : Measure (BrownianPath d)} (hμ : IsStandardBrownianLaw μ)
    {f : Euc d → ℝ} (hf : ContDiff ℝ 2 f) (hsupp : HasCompactSupport f)
    {U : Set (Euc d)} (hh : IsHarmonicOn f U) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (t : ℝ≥0), (t : ℝ) ≤ δ → ∀ x ∈ U,
      |(∫ ω, f (x + ω t) ∂μ) - f x| ≤ η * (t : ℝ) := by
  have hdpos : 0 < (d : ℝ) + 1 := by positivity
  let ε : ℝ := η / (2 * ((d : ℝ) + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨C, hC, hbound⟩ := standardBrownianLaw_uniform_harmonic_step_bound hμ hf hsupp hh hε
  let δ : ℝ := η / (2 * (C + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ, fun t ht x hx ↦ (hbound t x hx).trans ?_⟩
  have hεd : ε * (d : ℝ) ≤ η / 2 := by
    have heq : ε * ((d : ℝ) + 1) = η / 2 := by dsimp [ε]; field_simp
    have hle := mul_le_mul_of_nonneg_left (show (d : ℝ) ≤ (d : ℝ) + 1 by linarith) hε.le
    linarith
  have hCt : C * (t : ℝ) ≤ η / 2 := by
    have heq : δ * (C + 1) = η / 2 := by dsimp [δ]; field_simp
    have h1 : C * (t : ℝ) ≤ C * δ := mul_le_mul_of_nonneg_left ht hC
    have h2 : C * δ ≤ δ * (C + 1) := by nlinarith [hδ.le]
    linarith
  have ht0 : 0 ≤ (t : ℝ) := t.coe_nonneg
  nlinarith [mul_le_mul_of_nonneg_right hεd ht0, mul_le_mul_of_nonneg_right hCt ht0]

end BouRabeeGwynne
