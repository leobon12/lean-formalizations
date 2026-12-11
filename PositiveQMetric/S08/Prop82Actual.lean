import PositiveQMetric.S08.ActualInputs
import PositiveQMetric.S08.Proposition82Borel
import PositiveQMetric.S08.Proposition82Orthant
import PositiveQMetric.S08.OrthantBorel

/-!
# Proposition 8.2 for the actual fields, with no named input (PR-SV-08, round 2)

Blueprint SV-08.13 (and SV-08.11–SV-08.12 for the orthants). The four forms of Proposition 8.2 proved
in rounds 1–13 (`proposition_8_2`, `proposition_8_2_borel`, `proposition_8_2_orthant`,
`proposition_8_2_orthant_borel`) are instantiated with the actual objects of the paper; every named
input is discharged by a landed result:

| input | producer |
|---|---|
| (2.10) `ConvolutionDecompositionInput` | `convolutionDecompositionInput_source` (S03/SourceBridge, F-0) |
| symmetry `ConvolutionSymmetryInput` | `convolutionSymmetryInput_source` (S03/SourceBridge) |
| fine restriction `FineRestrictionInput` | `fineRestrictionInput_source` (S03/SourceBridge) |
| measurability of `X`, `H`, `F` | `measurable_sourceStationary`, `Bridges.measurable_sourceSharp`, `measurable_sourceFine` |
| (7.3) `S08EnvelopeRatiosInput` | `s08EnvelopeRatiosInput_conv` (S08/B_Source, from §7's `convolution_reference_envelope_ratios`) with §4's `s04WeightedErasureInput_holds` and `s04AnnularQuantileRateInput_source` |
| (7.4) `S08ReferenceUpperMomentInput` | `s08ReferenceUpperMomentInput_conv` (S08/ActualInputs, from §7's `s07_final_conv_normalized_point_moment`) |
| (5.5) `S08InverseCrossingTailInput` | `s08InverseCrossingTailInput_conv` (S08/ActualInputs, from §5's `crossing_inverse_tail_conv`) |
| (2.14) for `H` | `e21PolynomialOscillationInput_source` (E-21's `sharp_field_polynomial_oscillation_pairs`) |
| (2.14) for `X` | `s08_stationary_polynomial_oscillation_pairs` (S08/ActualInputs, from E-21's `stationary_field_polynomial_oscillation_tail`) |
| Lemma 2.5(1) for `H`, `X` | `s08AbsoluteSupMomentInput_sharpSource`, `s08AbsoluteSupMomentInput_stationary` (S08/B_Source, E-21) |
| positivity of `C_n` | `crossingEnvelope_pos`, `s08SrcQuantile_pos` |
| prelimit metric, upper comparison | `approximation_internal_le` (open sets), `approximation_internal_le_any` (orthant pieces) |
| prelimit metric, lower comparison | `approximation_lfppMetric_le` |

The exponent is the paper's `Q = annularQ K ξ` (§4/§6). Generated from the four source statements
by `planning/drafts/PR-SV-08/gen_actual.py` (conclusions copied verbatim, objects substituted).
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- **Proposition 8.2 (interior, SV-08.13), actual fields, with no named input.** `proposition_8_2` instantiated with the actual
objects: `H = sourceSharp Hs _`, `X = sourceStationary ρ Fd`, `F = sourceFine ρ Fd Hs _`, the literal
§7 envelopes `A = s08SrcA`, `C = s08SrcC` at `Q = annularQ K ξ` (so `B = combinedEnvelope A C`,
`R_N = recordRatio A C N`) and the prelimit metric `D = s08PrelimitMetric ξ ρ Fd`. Every named input
is a landed result (see the module docstring). The hypotheses are the defining properties of the
data and the source's parameter ranges (§5/§7's `R`, `p₀`, `θ`, `η₇`; the moment order
`0 < p < 1/8` with `2pξ < Q`). -/
theorem proposition_8_2_actual [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    {p : ℝ} (hp : 0 < p) (hp8 : p < 1 / 8) (hpξ : 2 * p * ξ ^ 2 < ξ * annularQ K ξ)
    {R : ℕ} (hR : 0 < R) {η₇ : ℝ} (hη₇ : 0 < η₇) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {θ : ℝ≥0∞} (hθ1 : θ ≤ 1) (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hpSmall : (7 : ℝ≥0∞) ^ d * ENNReal.ofReal p₀ ≤
      θ ^ ((⌈2 * (5 * (R : ℝ) + RK + (Rρ + 1)) / (R : ℝ)⌉₊ + 1) ^ d))
    (hsmall : ENNReal.ofReal p₀ ≤ θ ^ ((⌈2 * (2 * (R : ℝ) + (RK + (Rρ + 1)))⌉₊ + 1) ^ d))
    {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η) (hηr : η ≤ r₀) :
    ∃ (L₀ : ℕ) (C c : ℝ), 1 ≤ L₀ ∧ 0 < C ∧ 0 < c ∧
    ∃ (core : ℕ → ℕ → Ω → PolygonalTrace (Space d)) (Y : ℕ → ℕ → Ω → ℝ≥0∞),
      (∀ N L, Measurable (Y N L)) ∧
      (∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ N L : ℕ, L₀ ≤ L →
        ∫⁻ ω, Y N L ω ^ q ∂P ≤ ENNReal.ofReal (Real.exp (Cq * L))) ∧
      ∀ N L ω, L₀ ≤ L →
        IsConnected (core N L ω).trace ∧ (core N L ω).trace ⊆ s08Band (r₀ - η) (r₁ + η) ∧
        (core N L ω).mass (fun z => ENNReal.ofReal (Real.exp (ξ * (sourceStationary ρ Fd) N ω z))) ≤
          ENNReal.ofReal (combinedEnvelope (s08SrcA P ξ p ρ Fd) (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N) * Y N L ω ∧
        (∀ x ∈ s08TestBand (d := d) r₀ r₁, ∃ y ∈ (core N L ω).trace, y ∈ cbox x (η / 4)) ∧
        ∀ Parm : ℝ → Space d, ((s08PrelimitMetric ξ ρ Fd) N ω).IsCurve Parm 0 1 → ((s08PrelimitMetric ξ ρ Fd) N ω).len Parm 0 1 ≠ ⊤ →
          ContinuousOn Parm (Icc 0 1) → MapsTo Parm (Icc 0 1) (s08TestBand r₀ r₁) →
          (∀ i, |Parm 0 i| ≤ r₀) → (∃ i, r₁ ≤ |Parm 1 i|) →
          ((s08PrelimitMetric ξ ρ Fd) N ω).internalSetDist (s08Band (r₀ - η) (r₁ + η))
              {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = Parm s}
              {y | (y : Space d) ∈ (core N L ω).trace} ≤
            ENNReal.ofReal (C * recordRatio (s08SrcA P ξ p ρ Fd) (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N * Real.exp (-(c * Real.log 2) * L)) *
              ((s08PrelimitMetric ξ ρ Fd) N ω).len Parm 0 1
  := by
  have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hp0 : 0 < ENNReal.ofReal p₀ := ENNReal.ofReal_pos.mpr hp₀
  have hp1 : ENNReal.ofReal p₀ < 1 := ENNReal.ofReal_lt_one.mpr hp₁
  exact proposition_8_2 hd P hW
    (convolutionDecompositionInput_source hW K hF ρ hH)
    (convolutionSymmetryInput_source hW K hF ρ)
    (measurable_sourceStationary ρ hF.measurable)
    (Bridges.measurable_sourceSharp (fun k => (hH k).continuous) (fun k => (hH k).measurable))
    (measurable_sourceFine ρ hF.measurable (fun k => (hH k).continuous)
      (fun k => (hH k).measurable))
    (fineRestrictionInput_source hW K hF ρ hH hK hRρ hρ) hRρ hρ hξ
    (s08SrcA P ξ p ρ Fd) (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd)
    (crossingEnvelope_pos (s08SrcQuantile_pos hF ρ hRpos hp0 hp1) _)
    (s08EnvelopeRatiosInput_conv (p := p) (Q := annularQ K ξ) hd hW K hF ρ hH hK hRK hRρ hρ
      S04.B2.s04WeightedErasureInput_holds hξ hRpos hη₇ hp0 hp1 hθ1 hpSmall hθ
      (s04AnnularQuantileRateInput_source hd hW K hH hξ rfl hRpos hp0 hp1))
    hp
    (s08ReferenceUpperMomentInput_conv hd hW K hF ρ hH hK hRK hRρ hρ hξ hRpos hη₇ hp hp0 hp1
      hθ1 hpSmall hθ hp8 hpξ)
    (s08InverseCrossingTailInput_conv hW K hF ρ hH hK hRK hRρ hρ hξ hR hp₀ hp₁ hθ1 hθ hsmall
      (annularQ K ξ) η₇)
    (e21PolynomialOscillationInput_source hW K hH)
    (s08_stationary_polynomial_oscillation_pairs hW K ρ hF)
    (s08AbsoluteSupMomentInput_sharpSource hW K hH)
    (s08AbsoluteSupMomentInput_stationary K ρ hW hF)
    hr₀ hr hη hηr (s08PrelimitMetric ξ ρ Fd)
    (fun N ω U hU x y hx hy => approximation_internal_le ξ ρ _ (Fd ω) hU x y hx hy)
    (fun N ω x y => approximation_lfppMetric_le ξ ρ _ (Fd ω) x y)

/-- **Proposition 8.2 (interior, Borel form), actual fields, with no named input.** `proposition_8_2_borel` instantiated with the actual
objects: `H = sourceSharp Hs _`, `X = sourceStationary ρ Fd`, `F = sourceFine ρ Fd Hs _`, the literal
§7 envelopes `A = s08SrcA`, `C = s08SrcC` at `Q = annularQ K ξ` (so `B = combinedEnvelope A C`,
`R_N = recordRatio A C N`) and the prelimit metric `D = s08PrelimitMetric ξ ρ Fd`. Every named input
is a landed result (see the module docstring). The hypotheses are the defining properties of the
data and the source's parameter ranges (§5/§7's `R`, `p₀`, `θ`, `η₇`; the moment order
`0 < p < 1/8` with `2pξ < Q`). -/
theorem proposition_8_2_borel_actual [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    {p : ℝ} (hp : 0 < p) (hp8 : p < 1 / 8) (hpξ : 2 * p * ξ ^ 2 < ξ * annularQ K ξ)
    {R : ℕ} (hR : 0 < R) {η₇ : ℝ} (hη₇ : 0 < η₇) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {θ : ℝ≥0∞} (hθ1 : θ ≤ 1) (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hpSmall : (7 : ℝ≥0∞) ^ d * ENNReal.ofReal p₀ ≤
      θ ^ ((⌈2 * (5 * (R : ℝ) + RK + (Rρ + 1)) / (R : ℝ)⌉₊ + 1) ^ d))
    (hsmall : ENNReal.ofReal p₀ ≤ θ ^ ((⌈2 * (2 * (R : ℝ) + (RK + (Rρ + 1)))⌉₊ + 1) ^ d))
    {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η) (hηr : η ≤ r₀) :
    ∃ (L₀ : ℕ) (C c : ℝ), 1 ≤ L₀ ∧ 0 < C ∧ 0 < c ∧
    ∃ (E : ℕ → ℕ → Set Ω) (core : ℕ → ℕ → Ω → PolygonalTrace (Space d))
      (Y : ℕ → ℕ → Ω → ℝ≥0∞),
      (∀ N j, MeasurableSet (E N j)) ∧ (∀ N L, CountablyBorel (core N L)) ∧
      (∀ N L ω ω', L₀ ≤ L → (∀ j, ω ∈ E N j ↔ ω' ∈ E N j) →
        (∀ z ∈ cbox (0 : Space d) (r₁ + η + Rρ), (sourceStationary ρ Fd) N ω z = (sourceStationary ρ Fd) N ω' z) →
        (∀ (t : ℝ≥0), ∀ z ∈ cbox (0 : Space d) (r₁ + η + Rρ), (sourceSharp Hs fun k => (hH k).continuous) t ω z = (sourceSharp Hs fun k => (hH k).continuous) t ω' z) →
        core N L ω = core N L ω' ∧ Y N L ω = Y N L ω') ∧
      (∀ (N L : ℕ) (ω ω' : Ω), L₀ ≤ L → ω ∈ regularSplitEvent P ρ (sourceSharp Hs fun k => (hH k).continuous) (sourceStationary ρ Fd) (sourceFine ρ Fd Hs fun k => (hH k).continuous) →
        ω' ∈ regularSplitEvent P ρ (sourceSharp Hs fun k => (hH k).continuous) (sourceStationary ρ Fd) (sourceFine ρ Fd Hs fun k => (hH k).continuous) →
        (∀ (p : CutoffPair), ∀ z ∈ cbox (0 : Space d) (r₁ + 2 * η + Rρ + 4), (sourceFine ρ Fd Hs fun k => (hH k).continuous) p ω z = (sourceFine ρ Fd Hs fun k => (hH k).continuous) p ω' z) →
        (∀ z ∈ cbox (0 : Space d) (r₁ + 2 * η + Rρ + 4), (sourceStationary ρ Fd) N ω z = (sourceStationary ρ Fd) N ω' z) →
        (∀ (t : ℝ≥0), ∀ z ∈ cbox (0 : Space d) (r₁ + 2 * η + Rρ + 4), (sourceSharp Hs fun k => (hH k).continuous) t ω z = (sourceSharp Hs fun k => (hH k).continuous) t ω' z) →
        core N L ω = core N L ω' ∧ Y N L ω = Y N L ω') ∧
      (∀ N L, Measurable (Y N L)) ∧
      (∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ N L : ℕ, L₀ ≤ L →
        ∫⁻ ω, Y N L ω ^ q ∂P ≤ ENNReal.ofReal (Real.exp (Cq * L))) ∧
      ∀ N L ω, L₀ ≤ L →
        IsConnected (core N L ω).trace ∧ (core N L ω).trace ⊆ s08Band (r₀ - η) (r₁ + η) ∧
        (core N L ω).mass (fun z => ENNReal.ofReal (Real.exp (ξ * (sourceStationary ρ Fd) N ω z))) ≤
          ENNReal.ofReal (combinedEnvelope (s08SrcA P ξ p ρ Fd) (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N) * Y N L ω ∧
        (∀ x ∈ s08TestBand (d := d) r₀ r₁, ∃ y ∈ (core N L ω).trace, y ∈ cbox x (η / 4)) ∧
        (∀ (k : ℕ) (Parms : Fin k → ℝ → Space d), (∀ j, ((s08PrelimitMetric ξ ρ Fd) N ω).IsCurve (Parms j) 0 1 ∧
            ((s08PrelimitMetric ξ ρ Fd) N ω).len (Parms j) 0 1 ≠ ⊤ ∧ ContinuousOn (Parms j) (Icc 0 1) ∧
            MapsTo (Parms j) (Icc 0 1) (s08TestBand r₀ r₁) ∧ (∀ i, |Parms j 0 i| ≤ r₀) ∧
            (∃ i, r₁ ≤ |Parms j 1 i|)) →
          ∃ net : PolygonalTrace (Space d), IsConnected net.trace ∧ (core N L ω).trace ⊆ net.trace ∧
            net.trace ⊆ s08Band (r₀ - η) (r₁ + η) ∧
            (∀ j, ∃ s ∈ Icc (0 : ℝ) 1, Parms j s ∈ net.trace) ∧
            net.mass (fun z => ENNReal.ofReal (Real.exp (ξ * (sourceStationary ρ Fd) N ω z))) ≤
              ENNReal.ofReal (3 * C * recordRatio (s08SrcA P ξ p ρ Fd) (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N * Real.exp (-(c * Real.log 2) * L)) *
                ∑ j, ((s08PrelimitMetric ξ ρ Fd) N ω).len (Parms j) 0 1 + ENNReal.ofReal (combinedEnvelope (s08SrcA P ξ p ρ Fd) (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N) * Y N L ω) ∧
        ∀ Parm : ℝ → Space d, ((s08PrelimitMetric ξ ρ Fd) N ω).IsCurve Parm 0 1 → ((s08PrelimitMetric ξ ρ Fd) N ω).len Parm 0 1 ≠ ⊤ →
          ContinuousOn Parm (Icc 0 1) → MapsTo Parm (Icc 0 1) (s08TestBand r₀ r₁) →
          (∀ i, |Parm 0 i| ≤ r₀) → (∃ i, r₁ ≤ |Parm 1 i|) →
          ((s08PrelimitMetric ξ ρ Fd) N ω).internalSetDist (s08Band (r₀ - η) (r₁ + η))
              {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = Parm s}
              {y | (y : Space d) ∈ (core N L ω).trace} ≤
            ENNReal.ofReal (C * recordRatio (s08SrcA P ξ p ρ Fd) (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N * Real.exp (-(c * Real.log 2) * L)) *
              ((s08PrelimitMetric ξ ρ Fd) N ω).len Parm 0 1
  := by
  have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hp0 : 0 < ENNReal.ofReal p₀ := ENNReal.ofReal_pos.mpr hp₀
  have hp1 : ENNReal.ofReal p₀ < 1 := ENNReal.ofReal_lt_one.mpr hp₁
  exact proposition_8_2_borel hd P hW
    (convolutionDecompositionInput_source hW K hF ρ hH)
    (convolutionSymmetryInput_source hW K hF ρ)
    (measurable_sourceStationary ρ hF.measurable)
    (Bridges.measurable_sourceSharp (fun k => (hH k).continuous) (fun k => (hH k).measurable))
    (measurable_sourceFine ρ hF.measurable (fun k => (hH k).continuous)
      (fun k => (hH k).measurable))
    (fineRestrictionInput_source hW K hF ρ hH hK hRρ hρ) hRρ hρ hξ
    (s08SrcA P ξ p ρ Fd) (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd)
    (crossingEnvelope_pos (s08SrcQuantile_pos hF ρ hRpos hp0 hp1) _)
    (s08EnvelopeRatiosInput_conv (p := p) (Q := annularQ K ξ) hd hW K hF ρ hH hK hRK hRρ hρ
      S04.B2.s04WeightedErasureInput_holds hξ hRpos hη₇ hp0 hp1 hθ1 hpSmall hθ
      (s04AnnularQuantileRateInput_source hd hW K hH hξ rfl hRpos hp0 hp1))
    hp
    (s08ReferenceUpperMomentInput_conv hd hW K hF ρ hH hK hRK hRρ hρ hξ hRpos hη₇ hp hp0 hp1
      hθ1 hpSmall hθ hp8 hpξ)
    (s08InverseCrossingTailInput_conv hW K hF ρ hH hK hRK hRρ hρ hξ hR hp₀ hp₁ hθ1 hθ hsmall
      (annularQ K ξ) η₇)
    (e21PolynomialOscillationInput_source hW K hH)
    (s08_stationary_polynomial_oscillation_pairs hW K ρ hF)
    (s08AbsoluteSupMomentInput_sharpSource hW K hH)
    (s08AbsoluteSupMomentInput_stationary K ρ hW hF)
    hr₀ hr hη hηr (s08PrelimitMetric ξ ρ Fd)
    (fun N ω U hU x y hx hy => approximation_internal_le ξ ρ _ (Fd ω) hU x y hx hy)
    (fun N ω x y => approximation_lfppMetric_le ξ ρ _ (Fd ω) x y)

/-- **Proposition 8.2 for a clipped orthant, actual fields, with no named input.** `proposition_8_2_orthant` instantiated with the actual
objects: `H = sourceSharp Hs _`, `X = sourceStationary ρ Fd`, `F = sourceFine ρ Fd Hs _`, the literal
§7 envelopes `A = s08SrcA`, `C = s08SrcC` at `Q = annularQ K ξ` (so `B = combinedEnvelope A C`,
`R_N = recordRatio A C N`) and the prelimit metric `D = s08PrelimitMetric ξ ρ Fd`. Every named input
is a landed result (see the module docstring). The hypotheses are the defining properties of the
data and the source's parameter ranges (§5/§7's `R`, `p₀`, `θ`, `η₇`; the moment order
`0 < p < 1/8` with `2pξ < Q`). -/
theorem proposition_8_2_orthant_actual [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    {p : ℝ} (hp : 0 < p) (hp8 : p < 1 / 8) (hpξ : 2 * p * ξ ^ 2 < ξ * annularQ K ξ)
    {R : ℕ} (hR : 0 < R) {η₇ : ℝ} (hη₇ : 0 < η₇) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {θ : ℝ≥0∞} (hθ1 : θ ≤ 1) (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hpSmall : (7 : ℝ≥0∞) ^ d * ENNReal.ofReal p₀ ≤
      θ ^ ((⌈2 * (5 * (R : ℝ) + RK + (Rρ + 1)) / (R : ℝ)⌉₊ + 1) ^ d))
    (hsmall : ENNReal.ofReal p₀ ≤ θ ^ ((⌈2 * (2 * (R : ℝ) + (RK + (Rρ + 1)))⌉₊ + 1) ^ d))
    {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η) (hηr : η ≤ r₀)
    {clipped : Finset (Fin d)} {sg : Fin d → ℤ} (hsg : IsSignVec clipped sg) :
    ∃ (L₀ : ℕ) (C c : ℝ), 1 ≤ L₀ ∧ 0 < C ∧ 0 < c ∧
    ∃ (core : ℕ → ℕ → Ω → PolygonalTrace (Space d)) (Y : ℕ → ℕ → Ω → ℝ≥0∞),
      (∀ N L, Measurable (Y N L)) ∧
      (∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ N L : ℕ, L₀ ≤ L →
        ∫⁻ ω, Y N L ω ^ q ∂P ≤ ENNReal.ofReal (Real.exp (Cq * L))) ∧
      ∀ N L ω, L₀ ≤ L →
        IsConnected (core N L ω).trace ∧
        (core N L ω).trace ⊆ s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg ∧
        (core N L ω).mass (fun z => ENNReal.ofReal (Real.exp (ξ * (sourceStationary ρ Fd) N ω z))) ≤
          ENNReal.ofReal (combinedEnvelope (s08SrcA P ξ p ρ Fd) (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N) * Y N L ω ∧
        (∀ x ∈ s08TestBand (d := d) r₀ r₁ ∩ s08Orthant clipped sg, ∃ y ∈ (core N L ω).trace,
          y ∈ cbox x (η / 2)) ∧
        (∀ Parm : ℝ → Space d, ((s08PrelimitMetric ξ ρ Fd) N ω).IsCurve Parm 0 1 → ((s08PrelimitMetric ξ ρ Fd) N ω).len Parm 0 1 ≠ ⊤ →
          ContinuousOn Parm (Icc 0 1) →
          MapsTo Parm (Icc 0 1) (s08TestBand r₀ r₁ ∩ s08Orthant clipped sg) →
          (∀ i, |Parm 0 i| ≤ r₀) → (∃ i, r₁ ≤ |Parm 1 i|) →
          ((s08PrelimitMetric ξ ρ Fd) N ω).internalSetDist (s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg)
              {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = Parm s}
              {y | (y : Space d) ∈ (core N L ω).trace} ≤
            ENNReal.ofReal (C * recordRatio (s08SrcA P ξ p ρ Fd) (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N * Real.exp (-(c * Real.log 2) * L)) *
              ((s08PrelimitMetric ξ ρ Fd) N ω).len Parm 0 1) ∧
        ∀ (k : ℕ) (Parms : Fin k → ℝ → Space d), (∀ j, ((s08PrelimitMetric ξ ρ Fd) N ω).IsCurve (Parms j) 0 1 ∧
            0 < ((s08PrelimitMetric ξ ρ Fd) N ω).len (Parms j) 0 1 ∧ ((s08PrelimitMetric ξ ρ Fd) N ω).len (Parms j) 0 1 ≠ ⊤ ∧
            ContinuousOn (Parms j) (Icc 0 1) ∧
            MapsTo (Parms j) (Icc 0 1) (s08TestBand r₀ r₁ ∩ s08Orthant clipped sg) ∧
            (∀ i, |Parms j 0 i| ≤ r₀) ∧ (∃ i, r₁ ≤ |Parms j 1 i|)) →
          ∃ (Q : Fin k → ℝ → Space d) (a b : Fin k → ℝ),
            (∀ j, ((s08PrelimitMetric ξ ρ Fd) N ω).IsCurve (Q j) (a j) (b j) ∧
              MapsTo (Q j) (Icc (a j) (b j)) (s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg) ∧
              (∃ s ∈ Icc (0 : ℝ) 1, Q j (a j) = Parms j s) ∧ Q j (b j) ∈ (core N L ω).trace) ∧
            ∑ j, ((s08PrelimitMetric ξ ρ Fd) N ω).len (Q j) (a j) (b j) ≤
              2 * ENNReal.ofReal (C * recordRatio (s08SrcA P ξ p ρ Fd) (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N * Real.exp (-(c * Real.log 2) * L)) *
                ∑ j, ((s08PrelimitMetric ξ ρ Fd) N ω).len (Parms j) 0 1
  := by
  have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hp0 : 0 < ENNReal.ofReal p₀ := ENNReal.ofReal_pos.mpr hp₀
  have hp1 : ENNReal.ofReal p₀ < 1 := ENNReal.ofReal_lt_one.mpr hp₁
  exact proposition_8_2_orthant hd P hW
    (convolutionDecompositionInput_source hW K hF ρ hH)
    (convolutionSymmetryInput_source hW K hF ρ)
    (measurable_sourceStationary ρ hF.measurable)
    (Bridges.measurable_sourceSharp (fun k => (hH k).continuous) (fun k => (hH k).measurable))
    (measurable_sourceFine ρ hF.measurable (fun k => (hH k).continuous)
      (fun k => (hH k).measurable))
    (fineRestrictionInput_source hW K hF ρ hH hK hRρ hρ) hRρ hρ hξ
    (s08SrcA P ξ p ρ Fd) (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd)
    (crossingEnvelope_pos (s08SrcQuantile_pos hF ρ hRpos hp0 hp1) _)
    (s08EnvelopeRatiosInput_conv (p := p) (Q := annularQ K ξ) hd hW K hF ρ hH hK hRK hRρ hρ
      S04.B2.s04WeightedErasureInput_holds hξ hRpos hη₇ hp0 hp1 hθ1 hpSmall hθ
      (s04AnnularQuantileRateInput_source hd hW K hH hξ rfl hRpos hp0 hp1))
    hp
    (s08ReferenceUpperMomentInput_conv hd hW K hF ρ hH hK hRK hRρ hρ hξ hRpos hη₇ hp hp0 hp1
      hθ1 hpSmall hθ hp8 hpξ)
    (s08InverseCrossingTailInput_conv hW K hF ρ hH hK hRK hRρ hρ hξ hR hp₀ hp₁ hθ1 hθ hsmall
      (annularQ K ξ) η₇)
    (e21PolynomialOscillationInput_source hW K hH)
    (s08_stationary_polynomial_oscillation_pairs hW K ρ hF)
    (s08AbsoluteSupMomentInput_sharpSource hW K hH)
    (s08AbsoluteSupMomentInput_stationary K ρ hW hF)
    hr₀ hr hη hηr hsg (s08PrelimitMetric ξ ρ Fd)
    (fun N ω W' _ x y hx hy => approximation_internal_le_any ξ ρ _ (Fd ω) _ x y hx hy)
    (fun N ω x y => approximation_lfppMetric_le ξ ρ _ (Fd ω) x y)

/-- **Proposition 8.2 for a clipped orthant (Borel form), actual fields, with no named input.** `proposition_8_2_orthant_borel` instantiated with the actual
objects: `H = sourceSharp Hs _`, `X = sourceStationary ρ Fd`, `F = sourceFine ρ Fd Hs _`, the literal
§7 envelopes `A = s08SrcA`, `C = s08SrcC` at `Q = annularQ K ξ` (so `B = combinedEnvelope A C`,
`R_N = recordRatio A C N`) and the prelimit metric `D = s08PrelimitMetric ξ ρ Fd`. Every named input
is a landed result (see the module docstring). The hypotheses are the defining properties of the
data and the source's parameter ranges (§5/§7's `R`, `p₀`, `θ`, `η₇`; the moment order
`0 < p < 1/8` with `2pξ < Q`). -/
theorem proposition_8_2_orthant_borel_actual [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    {p : ℝ} (hp : 0 < p) (hp8 : p < 1 / 8) (hpξ : 2 * p * ξ ^ 2 < ξ * annularQ K ξ)
    {R : ℕ} (hR : 0 < R) {η₇ : ℝ} (hη₇ : 0 < η₇) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {θ : ℝ≥0∞} (hθ1 : θ ≤ 1) (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hpSmall : (7 : ℝ≥0∞) ^ d * ENNReal.ofReal p₀ ≤
      θ ^ ((⌈2 * (5 * (R : ℝ) + RK + (Rρ + 1)) / (R : ℝ)⌉₊ + 1) ^ d))
    (hsmall : ENNReal.ofReal p₀ ≤ θ ^ ((⌈2 * (2 * (R : ℝ) + (RK + (Rρ + 1)))⌉₊ + 1) ^ d))
    {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η) (hηr : η ≤ r₀)
    {clipped : Finset (Fin d)} {sg : Fin d → ℤ} (hsg : IsSignVec clipped sg) :
    ∃ (L₀ : ℕ) (C c : ℝ), 1 ≤ L₀ ∧ 0 < C ∧ 0 < c ∧
    ∃ (E : ℕ → ℕ → Set Ω) (core : ℕ → ℕ → Ω → PolygonalTrace (Space d))
      (Y : ℕ → ℕ → Ω → ℝ≥0∞),
      (∀ N j, MeasurableSet (E N j)) ∧ (∀ N L, CountablyBorel (core N L)) ∧
      (∀ N L ω ω', L₀ ≤ L → (∀ j, ω ∈ E N j ↔ ω' ∈ E N j) →
        (∀ z ∈ cbox (0 : Space d) (r₁ + η + (Rρ + 29)), (sourceStationary ρ Fd) N ω z = (sourceStationary ρ Fd) N ω' z) →
        (∀ (t : ℝ≥0), ∀ z ∈ cbox (0 : Space d) (r₁ + η + (Rρ + 29)), (sourceSharp Hs fun k => (hH k).continuous) t ω z = (sourceSharp Hs fun k => (hH k).continuous) t ω' z) →
        core N L ω = core N L ω' ∧ Y N L ω = Y N L ω') ∧
      (∀ (N L : ℕ) (ω ω' : Ω), L₀ ≤ L → ω ∈ regularSplitEvent P ρ (sourceSharp Hs fun k => (hH k).continuous) (sourceStationary ρ Fd) (sourceFine ρ Fd Hs fun k => (hH k).continuous) →
        ω' ∈ regularSplitEvent P ρ (sourceSharp Hs fun k => (hH k).continuous) (sourceStationary ρ Fd) (sourceFine ρ Fd Hs fun k => (hH k).continuous) →
        (∀ (p : CutoffPair), ∀ z ∈ cbox (0 : Space d) (r₁ + 2 * η + Rρ + 33), (sourceFine ρ Fd Hs fun k => (hH k).continuous) p ω z = (sourceFine ρ Fd Hs fun k => (hH k).continuous) p ω' z) →
        (∀ z ∈ cbox (0 : Space d) (r₁ + 2 * η + Rρ + 33), (sourceStationary ρ Fd) N ω z = (sourceStationary ρ Fd) N ω' z) →
        (∀ (t : ℝ≥0), ∀ z ∈ cbox (0 : Space d) (r₁ + 2 * η + Rρ + 33), (sourceSharp Hs fun k => (hH k).continuous) t ω z = (sourceSharp Hs fun k => (hH k).continuous) t ω' z) →
        core N L ω = core N L ω' ∧ Y N L ω = Y N L ω') ∧
      (∀ N L, Measurable (Y N L)) ∧
      (∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ N L : ℕ, L₀ ≤ L →
        ∫⁻ ω, Y N L ω ^ q ∂P ≤ ENNReal.ofReal (Real.exp (Cq * L))) ∧
      ∀ N L ω, L₀ ≤ L →
        IsConnected (core N L ω).trace ∧
        (core N L ω).trace ⊆ s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg ∧
        (core N L ω).mass (fun z => ENNReal.ofReal (Real.exp (ξ * (sourceStationary ρ Fd) N ω z))) ≤
          ENNReal.ofReal (combinedEnvelope (s08SrcA P ξ p ρ Fd) (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N) * Y N L ω ∧
        (∀ x ∈ s08TestBand (d := d) r₀ r₁ ∩ s08Orthant clipped sg, ∃ y ∈ (core N L ω).trace,
          y ∈ cbox x (η / 2)) ∧
        (∀ (k : ℕ) (Parms : Fin k → ℝ → Space d), (∀ j, ((s08PrelimitMetric ξ ρ Fd) N ω).IsCurve (Parms j) 0 1 ∧
            ((s08PrelimitMetric ξ ρ Fd) N ω).len (Parms j) 0 1 ≠ ⊤ ∧ ContinuousOn (Parms j) (Icc 0 1) ∧
            MapsTo (Parms j) (Icc 0 1) (s08TestBand r₀ r₁ ∩ s08Orthant clipped sg) ∧
            (∀ i, |Parms j 0 i| ≤ r₀) ∧ (∃ i, r₁ ≤ |Parms j 1 i|)) →
          ∃ net : PolygonalTrace (Space d), IsConnected net.trace ∧ (core N L ω).trace ⊆ net.trace ∧
            net.trace ⊆ s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg ∧
            (∀ j, ∃ s ∈ Icc (0 : ℝ) 1, Parms j s ∈ net.trace) ∧
            net.mass (fun z => ENNReal.ofReal (Real.exp (ξ * (sourceStationary ρ Fd) N ω z))) ≤
              ENNReal.ofReal (3 * C * recordRatio (s08SrcA P ξ p ρ Fd) (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N * Real.exp (-(c * Real.log 2) * L)) *
                ∑ j, ((s08PrelimitMetric ξ ρ Fd) N ω).len (Parms j) 0 1 + ENNReal.ofReal (combinedEnvelope (s08SrcA P ξ p ρ Fd) (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N) * Y N L ω) ∧
        (∀ Parm : ℝ → Space d, ((s08PrelimitMetric ξ ρ Fd) N ω).IsCurve Parm 0 1 → ((s08PrelimitMetric ξ ρ Fd) N ω).len Parm 0 1 ≠ ⊤ →
          ContinuousOn Parm (Icc 0 1) →
          MapsTo Parm (Icc 0 1) (s08TestBand r₀ r₁ ∩ s08Orthant clipped sg) →
          (∀ i, |Parm 0 i| ≤ r₀) → (∃ i, r₁ ≤ |Parm 1 i|) →
          ((s08PrelimitMetric ξ ρ Fd) N ω).internalSetDist (s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg)
              {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = Parm s}
              {y | (y : Space d) ∈ (core N L ω).trace} ≤
            ENNReal.ofReal (C * recordRatio (s08SrcA P ξ p ρ Fd) (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N * Real.exp (-(c * Real.log 2) * L)) *
              ((s08PrelimitMetric ξ ρ Fd) N ω).len Parm 0 1) ∧
        ∀ (k : ℕ) (Parms : Fin k → ℝ → Space d), (∀ j, ((s08PrelimitMetric ξ ρ Fd) N ω).IsCurve (Parms j) 0 1 ∧
            0 < ((s08PrelimitMetric ξ ρ Fd) N ω).len (Parms j) 0 1 ∧ ((s08PrelimitMetric ξ ρ Fd) N ω).len (Parms j) 0 1 ≠ ⊤ ∧
            ContinuousOn (Parms j) (Icc 0 1) ∧
            MapsTo (Parms j) (Icc 0 1) (s08TestBand r₀ r₁ ∩ s08Orthant clipped sg) ∧
            (∀ i, |Parms j 0 i| ≤ r₀) ∧ (∃ i, r₁ ≤ |Parms j 1 i|)) →
          ∃ (Q : Fin k → ℝ → Space d) (a b : Fin k → ℝ),
            (∀ j, ((s08PrelimitMetric ξ ρ Fd) N ω).IsCurve (Q j) (a j) (b j) ∧
              MapsTo (Q j) (Icc (a j) (b j)) (s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg) ∧
              (∃ s ∈ Icc (0 : ℝ) 1, Q j (a j) = Parms j s) ∧ Q j (b j) ∈ (core N L ω).trace) ∧
            ∑ j, ((s08PrelimitMetric ξ ρ Fd) N ω).len (Q j) (a j) (b j) ≤
              2 * ENNReal.ofReal (C * recordRatio (s08SrcA P ξ p ρ Fd) (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N * Real.exp (-(c * Real.log 2) * L)) *
                ∑ j, ((s08PrelimitMetric ξ ρ Fd) N ω).len (Parms j) 0 1
  := by
  have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hp0 : 0 < ENNReal.ofReal p₀ := ENNReal.ofReal_pos.mpr hp₀
  have hp1 : ENNReal.ofReal p₀ < 1 := ENNReal.ofReal_lt_one.mpr hp₁
  exact proposition_8_2_orthant_borel hd P hW
    (convolutionDecompositionInput_source hW K hF ρ hH)
    (convolutionSymmetryInput_source hW K hF ρ)
    (measurable_sourceStationary ρ hF.measurable)
    (Bridges.measurable_sourceSharp (fun k => (hH k).continuous) (fun k => (hH k).measurable))
    (measurable_sourceFine ρ hF.measurable (fun k => (hH k).continuous)
      (fun k => (hH k).measurable))
    (fineRestrictionInput_source hW K hF ρ hH hK hRρ hρ) hRρ hρ hξ
    (s08SrcA P ξ p ρ Fd) (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd)
    (crossingEnvelope_pos (s08SrcQuantile_pos hF ρ hRpos hp0 hp1) _)
    (s08EnvelopeRatiosInput_conv (p := p) (Q := annularQ K ξ) hd hW K hF ρ hH hK hRK hRρ hρ
      S04.B2.s04WeightedErasureInput_holds hξ hRpos hη₇ hp0 hp1 hθ1 hpSmall hθ
      (s04AnnularQuantileRateInput_source hd hW K hH hξ rfl hRpos hp0 hp1))
    hp
    (s08ReferenceUpperMomentInput_conv hd hW K hF ρ hH hK hRK hRρ hρ hξ hRpos hη₇ hp hp0 hp1
      hθ1 hpSmall hθ hp8 hpξ)
    (s08InverseCrossingTailInput_conv hW K hF ρ hH hK hRK hRρ hρ hξ hR hp₀ hp₁ hθ1 hθ hsmall
      (annularQ K ξ) η₇)
    (e21PolynomialOscillationInput_source hW K hH)
    (s08_stationary_polynomial_oscillation_pairs hW K ρ hF)
    (s08AbsoluteSupMomentInput_sharpSource hW K hH)
    (s08AbsoluteSupMomentInput_stationary K ρ hW hF)
    hr₀ hr hη hηr hsg (s08PrelimitMetric ξ ρ Fd)
    (fun N ω W' _ x y hx hy => approximation_internal_le_any ξ ρ _ (Fd ω) _ x y hx hy)
    (fun N ω x y => approximation_lfppMetric_le ξ ρ _ (Fd ω) x y)

end PositiveQMetric

#print axioms PositiveQMetric.proposition_8_2_actual
#print axioms PositiveQMetric.proposition_8_2_borel_actual
#print axioms PositiveQMetric.proposition_8_2_orthant_actual
#print axioms PositiveQMetric.proposition_8_2_orthant_borel_actual
