import PositiveQMetric.S07.LargeGap
import PositiveQMetric.S07.ReferenceEnvelopes
import PositiveQMetric.S07.Ratios

/-!
# Ratios of the actual LFPP envelopes

SV-07.5, Lemma 7.2/(7.3), paper text lines 1533–1547. These
specializations discharge the large-gap premise of the elementary ratio
lemma using SV-07.2–4, separately for the sharp and convolution models.
The reference shell retains its fixed wide radius `R`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open HigherDimLFPP
open HigherDimLQGMetric.DGZ
open scoped ENNReal NNReal

namespace PositiveQMetric

/-- The source-facing sharp-field ratio theorem. Neither the exponent
`1-ξQ` nor its shift by `η` is required to be positive. -/
theorem sharp_reference_envelope_ratios {d : ℕ} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (K : NoiseKernel d) (hd : 0 < d)
    {H : ℕ → Space d → Ω → ℝ} (hH : IsDyadicRealization K.1 P W H)
    {RK : ℝ} (hRK : ∀ x, RK ≤ ‖x‖ → K.1 x = 0)
    (hOsc : E21PolynomialOscillationInput P H) (hErase : S04WeightedErasureInput d)
    {ξ Q R p η δ : ℝ} (hξ : 0 < ξ) (hR : 1 ≤ R) (hη : 0 < η) (hδ : 0 < δ)
    {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5+RK)⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hRate : S04AnnularQuantileRateInput P H ξ R (1-ξ*Q) p0) :
    let A := referencePointMoment P ξ p H
    let c := fun n => LQGMetric.lowerQuantile
      (P.map (fun ω => S07.shellCrossing ξ R (H n · ω))) p0
    let C := crossingEnvelope c (1-ξ*Q-η)
    let B := combinedEnvelope A C
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t k : ℕ,
      pow2 ((1-ξ*Q-η)*k) ≤ C t / C (t+k) ∧
      C t / C (t+k) ≤ K * pow2 ((1-ξ*Q+δ)*k) ∧
      B t / B (t+k) ≤ K * pow2 ((1-ξ*Q+δ)*k) := by
  intro A c C B
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hc : ∀ n, 0 < c n := fun n => HigherDimLFPP.Conc.lowerQuantile_map_pos
    (measurable_acrossDist (hH.band n).continuous (hH.band n).measurable
      ξ 0 (2*R) R).aemeasurable
    (ae_of_all _ fun ω => acrossDist_pos hd ((hH.band n).continuous ω) hR0.le
      (by linarith)) hp0 hp1
  obtain ⟨M, hM⟩ := S07.sharp_crossing_quantile_large_gap K hd hH hRK hOsc hErase
    hξ hR hp0 hp1 hθ1 hpSmall hθ hRate hδ
  exact envelope_ratios_of_large_gap (A := A) hc (by linarith) hM

/-- The source-facing stationary-convolution ratio theorem. The actual
deleted-scale convolution and white-noise restriction data are retained. -/
theorem convolution_reference_envelope_ratios {d : ℕ} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) (hd : 0 < d)
    {ρ : Mollifier d} {H X : ℝ≥0 → Ω → C(Space d, ℝ)}
    {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F) {RK Rρ : ℝ}
    (hRestrict : FineRestrictionInput P W F RK Rρ) (hRK : 0 ≤ RK) (hRρ : 0 < Rρ)
    (hSupport : ∀ z, Rρ ≤ ‖z‖ → ρ.1 z = 0)
    (hOsc : E21PolynomialOscillationInput P (fun n x ω => H n ω x))
    (hErase : S04WeightedErasureInput d)
    {ξ Q R p η δ : ℝ} (hξ : 0 < ξ) (hR : 0 < R) (hη : 0 < η) (hδ : 0 < δ)
    (hSharp : ∀ n : ℕ, IsBandVersion P W K.1 ((2 : ℝ)^n)⁻¹ 1 (fun x ω => H n ω x))
    {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+Rρ)/R⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hXm : ∀ n : ℕ, ∀ x, Measurable (fun ω => X n ω x))
    (hFm : ∀ r : CutoffPair, ∀ x, Measurable (fun ω => F r ω x))
    (hRate : S04AnnularQuantileRateInput P (fun n x ω => H n ω x) ξ R (1-ξ*Q) p0) :
    let A := referencePointMoment P ξ p (fun (n : ℕ) x ω => X (n : ℝ≥0) ω x)
    let c := fun n : ℕ => LQGMetric.lowerQuantile
      (P.map (fun ω => S07.shellCrossing ξ R (X (n : ℝ≥0) ω))) p0
    let C := crossingEnvelope c (1-ξ*Q-η)
    let B := combinedEnvelope A C
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t k : ℕ,
      pow2 ((1-ξ*Q-η)*k) ≤ C t / C (t+k) ∧
      C t / C (t+k) ≤ K * pow2 ((1-ξ*Q+δ)*k) ∧
      B t / B (t+k) ≤ K * pow2 ((1-ξ*Q+δ)*k) := by
  intro A c C B
  have hc : ∀ n, 0 < c n := fun n => HigherDimLFPP.Conc.lowerQuantile_map_pos
    (measurable_acrossDist (fun ω => (X n ω).continuous) (hXm n)
      ξ 0 (2*R) R).aemeasurable
    (ae_of_all _ fun ω => acrossDist_pos hd (X n ω).continuous hR.le
      (by linarith)) hp0 hp1
  obtain ⟨M, hM⟩ := S07.crossing_quantile_large_gap hW K hd h210 hRestrict hRK hRρ
    hSupport hOsc hErase hξ hR hSharp hp0 hp1 hθ1 hpSmall hθ hXm hFm hRate hδ
  exact envelope_ratios_of_large_gap (A := A) hc (by linarith) hM

end PositiveQMetric

#print axioms PositiveQMetric.sharp_reference_envelope_ratios
#print axioms PositiveQMetric.convolution_reference_envelope_ratios
