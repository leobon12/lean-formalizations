import LQGMetric.Prob.Quantile
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lower-quantile tools for §§10–11

SV-10.1, SV-10.3, SV-10.7, SV-10.9–SV-10.11 (paper §§10–11, text lines
1970–2153) repeatedly convert probability bounds into bounds on fixed lower
quantiles. The low crossing level is used with a **strict** probability
margin, so no inference from an atom of probability exactly `p₀` is made.
The high point level is bounded through Markov's inequality on a `p`-th
power, which is the step "Markov's inequality gives `b_n ≤ (1-q)^{-1/p}A_n`"
at the end of the proof of Theorem 10.3 (text line 2071).
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace PositiveQMetric

/-- If the strict lower tail at `x` has probability strictly below the
level, the lower quantile is at least `x`. (No continuity of the law.) -/
theorem s10_le_lowerQuantile_of_lt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y)
    {p : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p < 1) {x : ℝ}
    (hlt : μ {ω | Y ω < x} < p) :
    x ≤ LQGMetric.lowerQuantile (μ.map Y) p := by
  by_contra hcon
  push Not at hcon
  have hle := (LQGMetric.le_measure_Iic_iff_lowerQuantile_le (μ := μ.map Y) hp0 hp1).2
    (le_refl (LQGMetric.lowerQuantile (μ.map Y) p))
  rw [Measure.map_apply hY measurableSet_Iic] at hle
  have hsub : Y ⁻¹' Iic (LQGMetric.lowerQuantile (μ.map Y) p) ⊆ {ω | Y ω < x} :=
    fun ω hω => lt_of_le_of_lt hω hcon
  exact absurd (hle.trans (measure_mono hsub)) (not_le.mpr hlt)

/-- A probability lower bound for `{Y ≤ x}` at the level bounds the lower
quantile from above. -/
theorem s10_lowerQuantile_le_of_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y)
    {p : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p < 1) {x : ℝ}
    (hge : p ≤ μ {ω | Y ω ≤ x}) :
    LQGMetric.lowerQuantile (μ.map Y) p ≤ x := by
  apply (LQGMetric.le_measure_Iic_iff_lowerQuantile_le (μ := μ.map Y) hp0 hp1).1
  rw [Measure.map_apply hY measurableSet_Iic]
  exact hge

/-- Markov's inequality on the `p`-th power at the high quantile level `q`:
`b ≤ (1-q)^{-1/p} A` when `A^p` bounds `E Y^p`. -/
theorem s10_lowerQuantile_le_markov {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y)
    (hY0 : ∀ ω, 0 ≤ Y ω) {p q A : ℝ} (hp : 0 < p) (hq0 : 0 < q) (hq1 : q < 1)
    (hA : 0 < A) (hint : Integrable (fun ω => Y ω ^ p) μ)
    (hmom : (∫ ω, Y ω ^ p ∂μ) ≤ A ^ p) :
    LQGMetric.lowerQuantile (μ.map Y) (ENNReal.ofReal q) ≤
      (1 - q) ^ (-1 / p) * A := by
  set x : ℝ := (1 - q) ^ (-1 / p) * A with hx
  have h1q : 0 < 1 - q := by linarith
  have hxpos : 0 < x := mul_pos (Real.rpow_pos_of_pos h1q _) hA
  have hxp : x ^ p = A ^ p / (1 - q) := by
    rw [hx, Real.mul_rpow (Real.rpow_pos_of_pos h1q _).le hA.le,
      ← Real.rpow_mul h1q.le]
    rw [show -1 / p * p = -1 by field_simp, Real.rpow_neg_one]
    field_simp
  have hApos : 0 < A ^ p := Real.rpow_pos_of_pos hA p
  -- Markov: x^p μ{x^p ≤ Y^p} ≤ E Y^p ≤ A^p
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => Real.rpow_nonneg (hY0 ω) p) hint (x ^ p)
  have hbad : μ.real {ω | x < Y ω} ≤ 1 - q := by
    have hsub : {ω | x < Y ω} ⊆ {ω | x ^ p ≤ Y ω ^ p} := fun ω hω =>
      Real.rpow_le_rpow hxpos.le (le_of_lt hω) hp.le
    have hm : μ.real {ω | x < Y ω} ≤ μ.real {ω | x ^ p ≤ Y ω ^ p} :=
      measureReal_mono hsub
    have hxp0 : 0 < x ^ p := Real.rpow_pos_of_pos hxpos p
    have key : x ^ p * μ.real {ω | x ^ p ≤ Y ω ^ p} ≤ A ^ p := hmark.trans hmom
    generalize μ.real {ω | x ^ p ≤ Y ω ^ p} = S at key hm
    rw [hxp, div_mul_eq_mul_div, div_le_iff₀ h1q] at key
    have h2 : S ≤ 1 - q := by nlinarith
    exact hm.trans h2
  apply s10_lowerQuantile_le_of_le hY (ENNReal.ofReal_pos.mpr hq0)
    (ENNReal.ofReal_lt_one.mpr hq1)
  have hmeas : MeasurableSet {ω | x < Y ω} := measurableSet_lt measurable_const hY
  have hcompl : {ω | Y ω ≤ x} = {ω | x < Y ω}ᶜ := by
    ext ω; simp [not_lt]
  rw [hcompl, prob_compl_eq_one_sub hmeas]
  have hb : μ {ω | x < Y ω} ≤ ENNReal.ofReal (1 - q) := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hbad
  calc
    ENNReal.ofReal q = 1 - ENNReal.ofReal (1 - q) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ h1q.le]
      congr 1; ring
    _ ≤ 1 - μ {ω | x < Y ω} := tsub_le_tsub_left hb 1

end PositiveQMetric

#print axioms PositiveQMetric.s10_le_lowerQuantile_of_lt
#print axioms PositiveQMetric.s10_lowerQuantile_le_of_le
#print axioms PositiveQMetric.s10_lowerQuantile_le_markov
