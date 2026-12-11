import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Inverting a rare Gaussian lower event

SV-06.13 of `blueprint/SV-06.md`; Proposition 6.2, paper text lines
1450–1489 (PDF pp. 27–28).  These scalar lemmas use the literal two-sided
Gaussian tail.  They make no assumption about a field realization or a
network, and so retain the Hilbert Lipschitz constant supplied by Lemma 6.1.
-/

noncomputable section

open MeasureTheory Set

namespace PositiveQMetric

/-- SV-06.13: the sharp scalar inversion, also valid for a prescribed
concentration centre.  The strict deviation tail is sufficient, including
when the lower event has atoms. -/
theorem centre_le_of_gaussian_rare_event
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} {μ T L c₀ m : ℝ} (hL : 0 < L)
    (htail : ∀ u : ℝ, 0 < u →
      P.real {ω | u < |Y ω - μ|} ≤ 2 * Real.exp (-u ^ 2 / (2 * L ^ 2)))
    (hrare : Real.exp (-c₀ * m) ≤ P.real {ω | Y ω ≤ T}) :
    μ ≤ T + L * Real.sqrt (2 * (c₀ * m + Real.log 2)) := by
  have hexp : Real.exp (-c₀ * m) ≤ 1 := hrare.trans measureReal_le_one
  have hcm : 0 ≤ c₀ * m := by
    have h := Real.exp_le_exp.mp (show Real.exp (-c₀ * m) ≤ Real.exp 0 by
      simpa only [Real.exp_zero] using hexp)
    linarith
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsqrt : 0 ≤ Real.sqrt (2 * (c₀ * m + Real.log 2)) := Real.sqrt_nonneg _
  have hsqrt_sq : (Real.sqrt (2 * (c₀ * m + Real.log 2))) ^ 2 =
      2 * (c₀ * m + Real.log 2) := Real.sq_sqrt (by positivity)
  by_contra hnot
  have hgap : L * Real.sqrt (2 * (c₀ * m + Real.log 2)) < μ - T := by
    linarith
  obtain ⟨u, hu₀, hu₁⟩ := exists_between hgap
  have hu : 0 < u := lt_of_le_of_lt (mul_nonneg hL.le hsqrt) hu₀
  have hsub : {ω | Y ω ≤ T} ⊆ {ω | u < |Y ω - μ|} := by
    intro ω hω
    change Y ω ≤ T at hω
    change u < |Y ω - μ|
    rw [abs_sub_comm]
    exact (show u < μ - Y ω by linarith).trans_le (le_abs_self _)
  have hp := hrare.trans ((measureReal_mono hsub).trans (htail u hu))
  have heq : 2 * Real.exp (-u ^ 2 / (2 * L ^ 2)) =
      Real.exp (Real.log 2 - u ^ 2 / (2 * L ^ 2)) := by
    rw [show Real.log 2 - u ^ 2 / (2 * L ^ 2) =
      Real.log 2 + (-u ^ 2 / (2 * L ^ 2)) by ring,
      Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [heq] at hp
  have hexponent := Real.exp_le_exp.mp hp
  have hdiv : u ^ 2 / (2 * L ^ 2) ≤ c₀ * m + Real.log 2 := by linarith
  have hsq : u ^ 2 ≤ (c₀ * m + Real.log 2) * (2 * L ^ 2) :=
    (div_le_iff₀ (by positivity)).mp hdiv
  have hstrict : (L * Real.sqrt (2 * (c₀ * m + Real.log 2))) ^ 2 < u ^ 2 :=
    pow_lt_pow_left₀ hu₀ (mul_nonneg hL.le hsqrt) (by norm_num)
  rw [mul_pow, hsqrt_sq] at hstrict
  nlinarith

/-- SV-06.13, Proposition 6.2 (lines 1450–1489): an integrable variable
with Gaussian deviations and a lower event of probability `exp (-c₀m)`
has the claimed upper bound for its expectation. -/
theorem integral_le_of_gaussian_rare_event
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (_hY : Integrable Y P) {T L c₀ m : ℝ} (hL : 0 < L)
    (htail : ∀ u : ℝ, 0 < u →
      P.real {ω | u < |Y ω - ∫ x, Y x ∂P|} ≤
        2 * Real.exp (-u ^ 2 / (2 * L ^ 2)))
    (hrare : Real.exp (-c₀ * m) ≤ P.real {ω | Y ω ≤ T}) :
    ∫ x, Y x ∂P ≤ T + L * Real.sqrt (2 * (c₀ * m + Real.log 2)) :=
  centre_le_of_gaussian_rare_event hL htail hrare

private theorem rare_event_error_le
    {C c₀ A m L : ℝ} (hC : 0 ≤ C) (hc₀ : 0 ≤ c₀) (hA : 0 ≤ A)
    (hm : 0 ≤ m) (hLsq : L ^ 2 ≤ C * A) :
    L * Real.sqrt (2 * (c₀ * m + Real.log 2)) ≤
      Real.sqrt (2 * C * (c₀ + Real.log 2)) * Real.sqrt (A * (m + 1)) := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlinear : 2 * (c₀ * m + Real.log 2) ≤
      2 * (c₀ + Real.log 2) * (m + 1) := by
    nlinarith [mul_nonneg hlog hm]
  calc
    L * Real.sqrt (2 * (c₀ * m + Real.log 2)) ≤
        Real.sqrt (C * A) * Real.sqrt (2 * (c₀ + Real.log 2) * (m + 1)) :=
      mul_le_mul (Real.le_sqrt_of_sq_le hLsq) (Real.sqrt_le_sqrt hlinear)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (2 * C * (c₀ + Real.log 2)) * Real.sqrt (A * (m + 1)) := by
      rw [← Real.sqrt_mul (mul_nonneg hC hA),
        ← Real.sqrt_mul (by positivity : 0 ≤ 2 * C * (c₀ + Real.log 2))]
      congr 1
      ring

/-- SV-06.13: one constant works for every `λ,n,m`, every deterministic
datum encoded by `Y`, and every slack `ε`, once the concentration constant
`C` and counting constant `c₀` have been fixed.  Applied to
`Y = log (F/Cₙ)`, the hypotheses are exactly the scalar outputs of steps
11–12, and the conclusion is the mean estimate in Proposition 6.2,
paper text lines 1450–1460. -/
theorem gaussian_rare_event_uniform_mean_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {C c₀ : ℝ} (hC : 0 ≤ C) (hc₀ : 0 ≤ c₀) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (n m : ℕ) (lam ε L : ℝ) (Y : Ω → ℝ), Integrable Y P → 0 < L →
        L ^ 2 ≤ C * ((n : ℝ) + 1 + lam ^ 2) →
        (∀ u : ℝ, 0 < u →
          P.real {ω | u < |Y ω - ∫ x, Y x ∂P|} ≤
            2 * Real.exp (-u ^ 2 / (2 * L ^ 2))) →
        Real.exp (-c₀ * (m : ℝ)) ≤
          P.real {ω | Y ω ≤ Real.log 4 + lam * ε * (m : ℝ)} →
        ∫ x, Y x ∂P ≤ lam * ε * (m : ℝ) +
          C₁ * Real.sqrt (((n : ℝ) + 1 + lam ^ 2) * ((m : ℝ) + 1)) + C₁ := by
  let C₁ := Real.sqrt (2 * C * (c₀ + Real.log 2)) + Real.log 4 + 1
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  refine ⟨C₁, hC₁, ?_⟩
  intro n m lam ε L Y hY hL hLsq htail hrare
  have hmean := integral_le_of_gaussian_rare_event hY hL htail hrare
  have herror := rare_event_error_le hC hc₀
    (show 0 ≤ (n : ℝ) + 1 + lam ^ 2 by positivity)
    (show 0 ≤ (m : ℝ) by positivity) hLsq
  have hconst : Real.sqrt (2 * C * (c₀ + Real.log 2)) ≤ C₁ := by
    dsimp [C₁]
    linarith
  have hlogconst : Real.log 4 ≤ C₁ := by
    dsimp [C₁]
    linarith [Real.sqrt_nonneg (2 * C * (c₀ + Real.log 2))]
  have hmul := mul_le_mul_of_nonneg_right hconst
    (Real.sqrt_nonneg (((n : ℝ) + 1 + lam ^ 2) * ((m : ℝ) + 1)))
  linarith

end PositiveQMetric

#print axioms PositiveQMetric.centre_le_of_gaussian_rare_event
#print axioms PositiveQMetric.integral_le_of_gaussian_rare_event
#print axioms PositiveQMetric.gaussian_rare_event_uniform_mean_bound
