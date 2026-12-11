import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-!
# The literal coarse average in SV-09.20

Paper Proposition 9.3, (9.15), text lines 1880–1889 and 1941–1956.
The average is an ordinary integral on the independent coarse/fine product
space. These lemmas establish measurability, square integrability, preservation
of the mean, and positive-part Jensen before Efron–Stein is applied.
The application to `log F` uses the square-integrability proof in SV-09.6.
-/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace PositiveQMetric

/-- The exact coarse average; no disintegration or conditional representative is chosen. -/
def coarseAverage {H F : Type*} [MeasurableSpace H] (μH : Measure H)
    (Y : H × F → ℝ) (f : F) : ℝ := ∫ h, Y (h, f) ∂μH

theorem measurable_coarseAverage {H F : Type*} [MeasurableSpace H] [MeasurableSpace F]
    (μH : Measure H) [SFinite μH] {Y : H × F → ℝ} (hY : Measurable Y) :
    Measurable (coarseAverage μH Y) :=
  hY.stronglyMeasurable.integral_prod_left'.measurable

/-- Squaring a coarse average costs no second moment on a probability space. -/
theorem coarseAverage_sq_le {H F : Type*} [MeasurableSpace H]
    (μH : Measure H) [IsProbabilityMeasure μH] {Y : H × F → ℝ} {f : F}
    (hY : MemLp (fun h => Y (h, f)) 2 μH) :
    coarseAverage μH Y f ^ 2 ≤ ∫ h, Y (h, f) ^ 2 ∂μH := by
  have hv := variance_nonneg (fun h => Y (h, f)) μH
  rw [variance_eq_sub hY] at hv
  exact sub_nonneg.mp hv

/-- Square integrability and the exact mean identity of the actual coarse integral. -/
theorem memLp_coarseAverage_and_mean
    {H F : Type*} [MeasurableSpace H] [MeasurableSpace F]
    (μH : Measure H) (μF : Measure F)
    [IsProbabilityMeasure μH] [IsProbabilityMeasure μF]
    {Y : H × F → ℝ} (hYm : Measurable Y) (hY : MemLp Y 2 (μH.prod μF)) :
    MemLp (coarseAverage μH Y) 2 μF ∧
      (∫ f, coarseAverage μH Y f ∂μF) = ∫ ω, Y ω ∂(μH.prod μF) ∧
      (∫ f, coarseAverage μH Y f ^ 2 ∂μF) ≤
        ∫ ω, Y ω ^ 2 ∂(μH.prod μF) := by
  have hgm := measurable_coarseAverage μH hYm
  have hsq : Integrable (fun ω => Y ω ^ 2) (μH.prod μF) := hY.integrable_sq
  have hjensen : ∀ᵐ f ∂μF,
      coarseAverage μH Y f ^ 2 ≤ ∫ h, Y (h, f) ^ 2 ∂μH := by
    filter_upwards [hsq.prod_left_ae] with f hf
    apply coarseAverage_sq_le μH
    exact (memLp_two_iff_integrable_sq
      ((hYm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)).mpr hf
  have hgint : Integrable (fun f => coarseAverage μH Y f ^ 2) μF := by
    refine Integrable.mono' hsq.integral_prod_right (hgm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hjensen] with f hf
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (coarseAverage μH Y f))]
    exact hf
  refine ⟨(memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).mpr hgint, ?_, ?_⟩
  · exact (integral_prod_symm Y (hY.integrable one_le_two)).symm
  · calc
      _ ≤ ∫ f, ∫ h, Y (h, f) ^ 2 ∂μH ∂μF :=
        integral_mono_ae hgint hsq.integral_prod_right hjensen
      _ = _ := (integral_prod_symm _ hsq).symm

/-- Positive-part Jensen in the exact new-minus-old orientation. -/
theorem coarseAverage_refresh_posPart_le
    {H : Type*} [MeasurableSpace H] (μH : Measure H)
    {Ynew Yold : H → ℝ} (hnew : Integrable Ynew μH) (hold : Integrable Yold μH) :
    max ((∫ h, Ynew h ∂μH) - ∫ h, Yold h ∂μH) 0 ≤
      ∫ h, max (Ynew h - Yold h) 0 ∂μH := by
  have hdiff := hnew.sub hold
  have hpos := hdiff.sup (integrable_zero H ℝ μH)
  apply max_le
  · rw [← integral_sub hnew hold]
    exact integral_mono hdiff hpos (fun h => le_max_left _ _)
  · exact integral_nonneg (fun h => le_max_right _ _)

end PositiveQMetric

#print axioms PositiveQMetric.measurable_coarseAverage
#print axioms PositiveQMetric.coarseAverage_sq_le
#print axioms PositiveQMetric.memLp_coarseAverage_and_mean
#print axioms PositiveQMetric.coarseAverage_refresh_posPart_le
