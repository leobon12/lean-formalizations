import PositiveQMetric.S07.BoundedGaps
import PositiveQMetric.S07.PositiveMoments
import PositiveQMetric.S07.LogRates
import HigherDimLQGMetric.DGZ.FunctionalsMeas

/-!
# The envelopes of the actual reference variables

SV-07.1 and SV-07.6, (7.1) and Lemma 7.2, paper text lines 1498–1506,
1533–1553. The crossing variable is the actual wide-shell infimum at
radius `R`; it is not replaced by the unit-radius crossing quantile.
The inputs in the rate theorem are precisely the earlier reference
moment and crossing-rate assertions; no §7 estimate is assumed.
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace PositiveQMetric

/-- Finite positive extrema for (7.1), with the actual LFPP reference
moment and the actual lower wide-shell quantile. -/
theorem reference_envelopes_positive {d : ℕ} (hd : 3 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Space d → Ω → ℝ}
    (hX : ∀ n ω, Continuous (fun x => X n x ω))
    (hXm : ∀ n x, Measurable (X n x))
    {ξ p Q R a : ℝ} (hR : 0 < R) {p0 : ℝ≥0∞}
    (hp0 : 0 < p0) (hp1 : p0 < 1) (hMoment : S06ReferenceMomentInput P X ξ p Q) :
    let A := referencePointMoment P ξ p X
    let c := fun n => LQGMetric.lowerQuantile
      (P.map (fun ω => HigherDimLQGMetric.DGZ.acrossDist ξ (fun z => X n z ω)
        0 (2*R) R)) p0
    let C := crossingEnvelope c a
    let B := combinedEnvelope A C
    ∀ n : ℕ, 0 < A n ∧ 0 < c n ∧ 0 < C n ∧ 0 < B n ∧
      1 ≤ recordRatio A C n ∧ A n ≤ B n ∧ C n ≤ c n := by
  intro A c C B
  have hA : ∀ n, 0 < A n := fun n =>
    reference_point_moment_root_pos hd ξ p (X n) (hX n) (hMoment.1 n)
  have hc : ∀ n, 0 < c n := by
    intro n
    apply HigherDimLFPP.Conc.lowerQuantile_map_pos
      (HigherDimLQGMetric.DGZ.measurable_acrossDist (hX n) (hXm n) ξ 0 (2*R) R).aemeasurable
      (Filter.Eventually.of_forall (fun ω =>
        HigherDimLQGMetric.DGZ.acrossDist_pos (by omega) (hX n ω) hR.le (by linarith)))
      hp0 hp1
  have hC : ∀ n, 0 < C n := crossingEnvelope_pos hc a
  exact fun n => ⟨hA n, hc n, hC n, combinedEnvelope_pos hC n,
    one_le_recordRatio A C n, pointMoment_le_combinedEnvelope hC n,
    crossingEnvelope_le c a n⟩

/-- The common exponent and sublinear log record ratio for the actual
reference variables, conditional only on the earlier exponent providers. -/
theorem reference_envelopes_log_rates {d : ℕ} (hd : 3 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Space d → Ω → ℝ}
    (hX : ∀ n ω, Continuous (fun x => X n x ω))
    (hXm : ∀ n x, Measurable (X n x))
    {ξ p Q R η : ℝ} (hR : 0 < R) (hη : 0 < η) {p0 : ℝ≥0∞}
    (hp0 : 0 < p0) (hp1 : p0 < 1)
    (hMoment : S06ReferenceMomentInput P X ξ p Q)
    (hCross : S04AnnularQuantileRateInput P X ξ R (1 - ξ * Q) p0) :
    let χ := 1 - ξ * Q
    let A := referencePointMoment P ξ p X
    let c := fun n => LQGMetric.lowerQuantile
      (P.map (fun ω => HigherDimLQGMetric.DGZ.acrossDist ξ (fun z => X n z ω)
        0 (2*R) R)) p0
    let C := crossingEnvelope c (χ - η)
    let B := combinedEnvelope A C
    Tendsto (fun n : ℕ => Real.log (A n) / n) atTop (𝓝 (-χ * Real.log 2)) ∧
    Tendsto (fun n : ℕ => Real.log (C n) / n) atTop (𝓝 (-χ * Real.log 2)) ∧
    Tendsto (fun n : ℕ => Real.log (B n) / n) atTop (𝓝 (-χ * Real.log 2)) ∧
    Tendsto (fun n : ℕ => Real.log (recordRatio A C n) / n) atTop (𝓝 0) := by
  intro χ A c C B
  have hpos := reference_envelopes_positive hd hX hXm hR hp0 hp1 hMoment
    (a := χ - η)
  have hA : ∀ n, 0 < A n := fun n => (hpos n).1
  have hc : ∀ n, 0 < c n := fun n => (hpos n).2.1
  have hC : ∀ n, 0 < C n := fun n => (hpos n).2.2.1
  have hArate : Tendsto (fun n : ℕ => Real.log (A n) / n) atTop
      (𝓝 (-χ * Real.log 2)) := hMoment.2
  have hCrate : Tendsto (fun n : ℕ => Real.log (C n) / n) atTop
      (𝓝 (-χ * Real.log 2)) := crossingEnvelope_log_rate hc hη hCross
  exact ⟨hArate, hCrate, combinedEnvelope_log_rate hA hC hArate hCrate,
    recordRatio_log_sublinear hA hC hArate hCrate⟩

end PositiveQMetric
