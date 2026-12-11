import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# The finite-error objective inequality in SV-09.19

Paper Proposition 9.3, (9.14), text lines 1934–1947. The source announces
approximate minimizers at lines 1880–1887. The displayed error is retained
until the variance estimate is passed to the zero-error limit.

This file proves the numerical inequality for the actual three-term form
`M + A₀ + A₁` of (6.2). Its application to a refreshed marked network still
requires the geometric construction in SV-09.7–SV-09.13.
-/

noncomputable section

open Filter Topology

namespace PositiveQMetric

/-- Both additive penalties are controlled by the same total penalty increase. -/
theorem surgery_objective_le {M A₀ A₁ Δ d₀ d₁ lam Fnew : ℝ}
    (hM : 0 ≤ M) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁)
    (hΔ : 0 ≤ Δ) (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) (hlam : 0 ≤ lam)
    (hnew : Fnew ≤ M + Δ + A₀ * Real.exp (lam * d₀) +
      A₁ * Real.exp (lam * d₁)) :
    Fnew ≤ (M + A₀ + A₁ + Δ) * Real.exp (lam * (d₀ + d₁)) := by
  have h₀ : Real.exp (lam * d₀) ≤ Real.exp (lam * (d₀ + d₁)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have h₁ : Real.exp (lam * d₁) ≤ Real.exp (lam * (d₀ + d₁)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have he : 1 ≤ Real.exp (lam * (d₀ + d₁)) :=
    Real.one_le_exp_iff.mpr (mul_nonneg hlam (add_nonneg hd₀ hd₁))
  have hm := mul_le_mul_of_nonneg_left he (add_nonneg hM hΔ)
  have ha₀ := mul_le_mul_of_nonneg_left h₀ hA₀
  have ha₁ := mul_le_mul_of_nonneg_left h₁ hA₁
  nlinarith

/-- The logarithmic increment of a fixed approximate competitor includes its error.
The positive part is written as a maximum, with no totalized logarithm at zero. -/
theorem log_objective_refresh_posPart_le_nearMin
    {M A₀ A₁ Δ d₀ d₁ lam Fold Fnew ε Cn : ℝ}
    (hM : 0 ≤ M) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁)
    (hΔ : 0 ≤ Δ) (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) (hlam : 0 ≤ lam)
    (hCn : 0 < Cn) (hFold : 2 * Cn ≤ Fold) (hFnew : 0 < Fnew)
    (hε : 0 ≤ ε) (hnear : M + A₀ + A₁ ≤ Fold + ε)
    (hnew : Fnew ≤ M + Δ + A₀ * Real.exp (lam * d₀) +
      A₁ * Real.exp (lam * d₁)) :
    max (Real.log Fnew - Real.log Fold) 0 ≤
      Real.log (1 + Δ / Fold) + lam * (d₀ + d₁) +
        Real.log (1 + ε / (2 * Cn)) := by
  have hF : 0 < Fold := lt_of_lt_of_le (by positivity) hFold
  have hD : 0 < 1 + Δ / Fold := by positivity
  have hE : 0 < 1 + ε / Fold := by positivity
  have hEC : 0 < 1 + ε / (2 * Cn) := by positivity
  have hbase := surgery_objective_le hM hA₀ hA₁ hΔ hd₀ hd₁ hlam hnew
  have hbudget : Fnew ≤ (Fold + ε + Δ) * Real.exp (lam * (d₀ + d₁)) :=
    hbase.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _))
  have hfactor : Fold + ε + Δ ≤ Fold * ((1 + Δ / Fold) * (1 + ε / Fold)) := by
    have hid : Fold * ((1 + Δ / Fold) * (1 + ε / Fold)) =
        Fold + ε + Δ + Δ * ε / Fold := by
      field_simp [hF.ne']
      <;> ring
    rw [hid]
    have hnon : 0 ≤ Δ * ε / Fold := by positivity
    linarith
  have hprod : Fnew ≤ Fold * ((1 + Δ / Fold) * (1 + ε / Fold)) *
      Real.exp (lam * (d₀ + d₁)) :=
    hbudget.trans (mul_le_mul_of_nonneg_right hfactor (Real.exp_nonneg _))
  have hlog := Real.log_le_log hFnew hprod
  rw [Real.log_mul (mul_ne_zero hF.ne' (mul_pos hD hE).ne') (Real.exp_ne_zero _),
    Real.log_mul hF.ne' (mul_pos hD hE).ne', Real.log_mul hD.ne' hE.ne',
    Real.log_exp] at hlog
  have hdiv : ε / Fold ≤ ε / (2 * Cn) :=
    div_le_div_of_nonneg_left hε (by positivity) hFold
  have hlogerr := Real.log_le_log hE (add_le_add_right hdiv 1)
  have hnonD : 0 ≤ Real.log (1 + Δ / Fold) :=
    Real.log_nonneg (le_add_of_nonneg_right (div_nonneg hΔ hF.le))
  have hnonE : 0 ≤ Real.log (1 + ε / (2 * Cn)) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hnonlam : 0 ≤ lam * (d₀ + d₁) := mul_nonneg hlam (add_nonneg hd₀ hd₁)
  exact max_le (by linarith) (by linarith)

/-- The fixed-cutoff error tends to zero without taking a limit of graphs. -/
theorem nearMin_log_error_tendsto_zero (Cn : ℝ) :
    Tendsto (fun ε : ℝ => Real.log (1 + ε / (2 * Cn))) (𝓝 0) (𝓝 0) := by
  have h : Tendsto (fun ε : ℝ => 1 + ε / (2 * Cn)) (𝓝 0) (𝓝 1) := by
    simpa only [id_eq, zero_div, add_zero] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝 0) (𝓝 1)).add
        ((tendsto_id : Tendsto (fun ε : ℝ => ε) (𝓝 0) (𝓝 0)).div_const (2 * Cn)))
  simpa only [Real.log_one] using h.log one_ne_zero

end PositiveQMetric

#print axioms PositiveQMetric.surgery_objective_le
#print axioms PositiveQMetric.log_objective_refresh_posPart_le_nearMin
#print axioms PositiveQMetric.nearMin_log_error_tendsto_zero
