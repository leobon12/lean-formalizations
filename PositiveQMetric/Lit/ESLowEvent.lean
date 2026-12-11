import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory

namespace PositiveQMetric.Lit

/-- The low-event consequence (10.5) of a Bernstein tail. For an event
`X≤a` of probability at least `exp(-r)`, the mean exceeds `a` by at most
a square-root term and a linear term. -/
theorem mean_le_of_bernstein_low_event
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {a r v C c : ℝ}
    (hr : 0 ≤ r) (hv : 0 < v) (hC : 1 ≤ C) (hc : 0 < c)
    (htail : ∀ t : ℝ, 0 ≤ t → P.real {ω | t < |X ω - P[X]|} ≤
      C * Real.exp (-c * t ^ 2 / (v + t)))
    (hlow : Real.exp (-r) ≤ P.real {ω | X ω ≤ a}) :
    P[X] ≤ a + 2 * ((r + Real.log C) / c) +
      2 * Real.sqrt (v * ((r + Real.log C) / c)) := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hq : 0 ≤ (r + Real.log C) / c := div_nonneg (add_nonneg hr (Real.log_nonneg hC)) hc.le
  let q := (r + Real.log C) / c
  have hcq : c * q = r + Real.log C := by dsimp [q]; field_simp
  by_cases hmean : P[X] ≤ a
  · exact hmean.trans (by nlinarith [Real.sqrt_nonneg (v * ((r + Real.log C) / c))])
  have hd : 0 < P[X] - a := sub_pos.mpr (lt_of_not_ge hmean)
  let d := P[X] - a
  have hp : Real.exp (-r) ≤ C * Real.exp (-c * (d / 2) ^ 2 / (v + d / 2)) := by
    apply hlow.trans
    refine (measureReal_mono (μ := P) ?_ (measure_ne_top P _)).trans (htail (d / 2) (half_pos hd).le)
    intro ω hω
    change d / 2 < |X ω - P[X]|
    have hh := le_abs_self (P[X] - X ω)
    rw [abs_sub_comm] at hh
    dsimp [d] at *
    linarith
  have hlog : -r ≤ Real.log C + (-c * (d / 2) ^ 2 / (v + d / 2)) := by
    apply Real.exp_le_exp.mp
    simpa only [Real.exp_add, Real.exp_log hC0] using hp
  have hfrac : c * (d / 2) ^ 2 / (v + d / 2) ≤ r + Real.log C := by
    have heq : -c * (d / 2) ^ 2 / (v + d / 2) =
        -(c * (d / 2) ^ 2 / (v + d / 2)) := by ring
    rw [heq] at hlog
    linarith
  have hpoly := (div_le_iff₀ (show 0 < v + d / 2 by dsimp [d]; linarith)).mp hfrac
  rw [← hcq] at hpoly
  have hpoly' : d ^ 2 ≤ 4 * q * v + 2 * q * d := by
    apply (mul_le_mul_iff_right₀ hc).mp
    nlinarith
  have hsqrt : Real.sqrt (v * q) ^ 2 = v * q := Real.sq_sqrt (mul_nonneg hv.le hq)
  have hsqrt0 : 0 ≤ Real.sqrt (v * q) := Real.sqrt_nonneg _
  have hdub : d ≤ 2 * q + 2 * Real.sqrt (v * q) := by
    by_cases hqd : q ≤ d
    · have hh : (d - q) ^ 2 ≤ (q + 2 * Real.sqrt (v * q)) ^ 2 := by nlinarith
      have hle := (sq_le_sq₀ (sub_nonneg.mpr hqd) (by positivity)).mp hh
      linarith
    · linarith
  dsimp [d, q] at hdub
  linarith

end PositiveQMetric.Lit
