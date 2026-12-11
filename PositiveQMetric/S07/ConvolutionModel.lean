import PositiveQMetric.S07.SharpModel

/-!
# §7 in the stationary convolution model, with SV-07.5 discharged

Paper §7 (text lines 1498–1646) for the convolution model
`Xₙ = H_(0,∞) * ρ_(2^-n)`. The model field `n ↦ X n` and the sharp field
`n ↦ H n` are the actual continuous-map-valued fields of
`ConvolutionDecompositionInput`; the literal crossing quantiles and the
combined envelope are `s07CrossingQuantile` and `s07Envelope` of the model
field. The upper ratio (7.3) is `convolution_reference_envelope_ratios`;
the wrappers state SV-07.7, .8, .11, .13, .14–.15 for these literal
envelopes. The convolution terminal residual is kept explicit
(`S02TerminalResidualInput`).
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt obox)
open HigherDimLQGMetric.DGZ
open scoped ENNReal NNReal

namespace PositiveQMetric

/-- **SV-07.5 in the convolution model**, for every slack `δ > 0`. -/
theorem conv_envelope_ratio
    {d : ℕ} (hd : 3 ≤ d) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {ρ : Mollifier d} {H X : ℝ≥0 → Ω → C(Space d, ℝ)}
    {Fc : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X Fc) {RK Rρ : ℝ}
    (hRestrict : FineRestrictionInput P W Fc RK Rρ) (hRK : 0 ≤ RK) (hRρ : 0 < Rρ)
    (hSupport : ∀ z, Rρ ≤ ‖z‖ → ρ.1 z = 0)
    (hOsc : E21PolynomialOscillationInput P (fun n x ω => H n ω x))
    (hErase : S04WeightedErasureInput d)
    {ξ Q R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R) (hη : 0 < η) (hp : 0 < p)
    (hSharpBand : ∀ n : ℕ, IsBandVersion P W K.1 ((2 : ℝ)^n)⁻¹ 1 (fun x ω => H n ω x))
    {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+Rρ)/R⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hXm : ∀ n : ℕ, ∀ x, Measurable (fun ω => X n ω x))
    (hHm' : ∀ n : ℕ, ∀ x, Measurable (fun ω => H n ω x))
    (hFm : ∀ r : CutoffPair, ∀ x, Measurable (fun ω => Fc r ω x))
    (hRate : S04AnnularQuantileRateInput P (fun n x ω => H n ω x) ξ R (1-ξ*Q) p0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ Kr : ℝ, 1 ≤ Kr ∧ ∀ t k : ℕ,
      s07Envelope P (fun n : ℕ => X n) ξ p Q R η p0 t /
        s07Envelope P (fun n : ℕ => X n) ξ p Q R η p0 (t+k) ≤ Kr * pow2 ((1-ξ*Q+δ)*k) := by
  have hd0 : 0 < d := by omega
  obtain ⟨Kr, hKr, h⟩ := convolution_reference_envelope_ratios (p := p) hW K hd0 h210 hRestrict
    hRK hRρ hSupport hOsc hErase hξ hR hη hδ hSharpBand hp0 hp1 hθ1 hpSmall hθ hXm hFm hRate
  exact ⟨Kr, hKr, fun t k => (h t k).2.2⟩

/-- **SV-07.7 in the convolution model**. -/
theorem conv_normalized_point_moment {ι : Type}
    {d : ℕ} (hd : 3 ≤ d) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {ρ : Mollifier d} {H X : ℝ≥0 → Ω → C(Space d, ℝ)}
    {Fc : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X Fc) {RK Rρ : ℝ}
    (hRestrict : FineRestrictionInput P W Fc RK Rρ) (hRK : 0 ≤ RK) (hRρ : 0 < Rρ)
    (hSupport : ∀ z, Rρ ≤ ‖z‖ → ρ.1 z = 0)
    (hOsc : E21PolynomialOscillationInput P (fun n x ω => H n ω x))
    (hErase : S04WeightedErasureInput d)
    {ξ Q R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R) (hη : 0 < η) (hp : 0 < p)
    (hSharpBand : ∀ n : ℕ, IsBandVersion P W K.1 ((2 : ℝ)^n)⁻¹ 1 (fun x ω => H n ω x))
    {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+Rρ)/R⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hXm : ∀ n : ℕ, ∀ x, Measurable (fun ω => X n ω x))
    (hHm' : ∀ n : ℕ, ∀ x, Measurable (fun ω => H n ω x))
    (hFm : ∀ r : CutoffPair, ∀ x, Measurable (fun ω => Fc r ω x))
    (hRate : S04AnnularQuantileRateInput P (fun n x ω => H n ω x) ξ R (1-ξ*Q) p0)
    (hQ : 0 < Q) (hp8 : p < 1/8) {δ0 : ℝ} (hδ0 : 0 < δ0) (hδ0' : δ0 < ξ*Q - 2*p*ξ^2)
    (hLocal : E21LocalSupMomentInput P (fun k x ω => H k ω x) (fun k x ω => X k ω x))
    (hSup : S02GlobalSupMomentInput P (fun n : ℕ => H n) (fun n : ℕ => X n))
    (hRaw : S04RawCoreConstructionInput P (fun n : ℕ => H n) (fun n : ℕ => X n) ξ Q)
    (hMoment : S06ReferenceMomentInput P (fun (n : ℕ) x ω => X n ω x) ξ p Q)
    (Γ : E22BufferedFamily d ι) (u : ℝ) (hu : u = p ∨ u = 2*p ∨ u = 4*p) :
    ∃ M : ℝ, 0 < M ∧ ∀ (n : ℕ) (g : ι),
      Integrable (fun ω =>
        (lfppDistOn ξ (X n ω) (Γ.domain g) (Γ.x g) (Γ.y g) /
          s07Envelope P (fun n : ℕ => X n) ξ p Q R η p0 n)^u) P ∧
      (∫ ω, (lfppDistOn ξ (X n ω) (Γ.domain g) (Γ.x g) (Γ.y g) /
          s07Envelope P (fun n : ℕ => X n) ξ p Q R η p0 n)^u ∂P) ≤ M := by
  have hd0 : 0 < d := by omega
  obtain ⟨Kr, hKr, hratio⟩ := conv_envelope_ratio hd hW K h210 hRestrict hRK hRρ hSupport hOsc
    hErase hξ hR hη hp hSharpBand hp0 hp1 hθ1 hpSmall hθ hXm hHm' hFm hRate hδ0
  exact normalized_point_moment_of_ratio hd Γ (fun n : ℕ => H n) (fun n : ℕ => X n)
    (fun n => measurable_continuousMap_of_eval (hHm' n))
    (fun n => measurable_continuousMap_of_eval (hXm n)) hξ hQ hp hp8 hδ0' (by linarith)
    hLocal hSup hRaw hMoment _ (crossingEnvelope_pos (s07CrossingQuantile_pos hd0
      (fun n x => hXm n x) hR hp0 hp1) _) hratio u hu

/-- **SV-07.11 in the convolution model**. -/
theorem conv_upper_comparison
    {d : ℕ} (hd : 3 ≤ d) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {ρ : Mollifier d} {H X : ℝ≥0 → Ω → C(Space d, ℝ)}
    {Fc : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X Fc) {RK Rρ : ℝ}
    (hRestrict : FineRestrictionInput P W Fc RK Rρ) (hRK : 0 ≤ RK) (hRρ : 0 < Rρ)
    (hSupport : ∀ z, Rρ ≤ ‖z‖ → ρ.1 z = 0)
    (hOsc : E21PolynomialOscillationInput P (fun n x ω => H n ω x))
    (hErase : S04WeightedErasureInput d)
    {ξ Q R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R) (hη : 0 < η) (hp : 0 < p)
    (hSharpBand : ∀ n : ℕ, IsBandVersion P W K.1 ((2 : ℝ)^n)⁻¹ 1 (fun x ω => H n ω x))
    {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+Rρ)/R⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hXm : ∀ n : ℕ, ∀ x, Measurable (fun ω => X n ω x))
    (hHm' : ∀ n : ℕ, ∀ x, Measurable (fun ω => H n ω x))
    (hFm : ∀ r : CutoffPair, ∀ x, Measurable (fun ω => Fc r ω x))
    (hRate : S04AnnularQuantileRateInput P (fun n x ω => H n ω x) ξ R (1-ξ*Q) p0)
    (hQ : 0 < Q) (hp8 : p < 1/8) (hpQ : 8 * p * ξ < Q) {δ0 : ℝ} (hδ0 : 0 < δ0)
    (hδ0' : δ0 < ξ*Q - 2*p*ξ^2)
    (hLocal : E21LocalSupMomentInput P (fun k x ω => H k ω x) (fun k x ω => X k ω x))
    (hSup : S02GlobalSupMomentInput P (fun n : ℕ => H n) (fun n : ℕ => X n))
    (hRaw : S04RawCoreConstructionInput P (fun n : ℕ => H n) (fun n : ℕ => X n) ξ Q)
    (hMoment : S06ReferenceMomentInput P (fun (n : ℕ) x ω => X n ω x) ξ p Q)
    (G F : ℕ → ℕ → Ω → C(Space d, ℝ))
    (hSplit : S02ExactIndependentSplitInput P (fun (n : ℕ) x ω => X n ω x)
      (fun n ω => (X n ω).continuous) G F)
    (hFR : S02FineFiniteRangeInput P F)
    (hDev : S02CoarseSharpDeviationInput P G (fun n : ℕ => H n))
    (hGrowth : S02CoarseSupGrowthInput P G)
    (hBounded : S02BoundedCoarseSupInput P G)
    (hSharp : S06PointMomentRateInput P (fun n : ℕ => H n) ξ p Q (obox (0 : Space d) (3/2)) 0
      (HigherDimLFPP.e₁ d))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Kε : ℝ, 0 < Kε ∧ ∀ j m : ℕ,
      referencePointMoment P ξ p (fun (n : ℕ) x ω => X n ω x) (j+m) ≤
        Kε * s07Envelope P (fun n : ℕ => X n) ξ p Q R η p0 j *
          pow2 (-((1 - ξ * Q) - ε) * m) := by
  have hd0 : 0 < d := by omega
  obtain ⟨Kr, hKr, hratio⟩ := conv_envelope_ratio hd hW K h210 hRestrict hRK hRρ hSupport hOsc
    hErase hξ hR hη hp hSharpBand hp0 hp1 hθ1 hpSmall hθ hXm hHm' hFm hRate hδ0
  exact combinedEnvelope_upper_comparison hd (fun n : ℕ => X n) (fun n : ℕ => H n)
    (fun n => measurable_continuousMap_of_eval (hXm n))
    (fun n => measurable_continuousMap_of_eval (hHm' n)) G F hSplit hFR hOsc hDev hLocal
    hGrowth hBounded hSup hξ hQ hp hp8 hpQ hδ0' (by linarith) hSharp hRaw hMoment _
    (crossingEnvelope_pos (s07CrossingQuantile_pos hd0 (fun n x => hXm n x) hR hp0 hp1) _)
    hratio hε

/-- **SV-07.13 in the convolution model**. -/
theorem conv_simultaneous_records
    {d : ℕ} (hd : 3 ≤ d) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {ρ : Mollifier d} {H X : ℝ≥0 → Ω → C(Space d, ℝ)}
    {Fc : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X Fc) {RK Rρ : ℝ}
    (hRestrict : FineRestrictionInput P W Fc RK Rρ) (hRK : 0 ≤ RK) (hRρ : 0 < Rρ)
    (hSupport : ∀ z, Rρ ≤ ‖z‖ → ρ.1 z = 0)
    (hOsc : E21PolynomialOscillationInput P (fun n x ω => H n ω x))
    (hErase : S04WeightedErasureInput d)
    {ξ Q R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R) (hη : 0 < η) (hp : 0 < p)
    (hSharpBand : ∀ n : ℕ, IsBandVersion P W K.1 ((2 : ℝ)^n)⁻¹ 1 (fun x ω => H n ω x))
    {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+Rρ)/R⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hXm : ∀ n : ℕ, ∀ x, Measurable (fun ω => X n ω x))
    (hHm' : ∀ n : ℕ, ∀ x, Measurable (fun ω => H n ω x))
    (hFm : ∀ r : CutoffPair, ∀ x, Measurable (fun ω => Fc r ω x))
    (hRate : S04AnnularQuantileRateInput P (fun n x ω => H n ω x) ξ R (1-ξ*Q) p0)
    (hQ : 0 < Q) (hp8 : p < 1/8) (hpQ : 8 * p * ξ < Q) {δ0 : ℝ} (hδ0 : 0 < δ0)
    (hδ0' : δ0 < ξ*Q - 2*p*ξ^2)
    (hLocal : E21LocalSupMomentInput P (fun k x ω => H k ω x) (fun k x ω => X k ω x))
    (hSup : S02GlobalSupMomentInput P (fun n : ℕ => H n) (fun n : ℕ => X n))
    (hRaw : S04RawCoreConstructionInput P (fun n : ℕ => H n) (fun n : ℕ => X n) ξ Q)
    (hMoment : S06ReferenceMomentInput P (fun (n : ℕ) x ω => X n ω x) ξ p Q)
    (G F : ℕ → ℕ → Ω → C(Space d, ℝ))
    (hSplit : S02ExactIndependentSplitInput P (fun (n : ℕ) x ω => X n ω x)
      (fun n ω => (X n ω).continuous) G F)
    (hFR : S02FineFiniteRangeInput P F)
    (hDev : S02CoarseSharpDeviationInput P G (fun n : ℕ => H n))
    (hGrowth : S02CoarseSupGrowthInput P G)
    (hBounded : S02BoundedCoarseSupInput P G)
    (hSharp : S06PointMomentRateInput P (fun n : ℕ => H n) ξ p Q (obox (0 : Space d) (3/2)) 0
      (HigherDimLFPP.e₁ d))
    (hunbdd : ¬ BddAbove (range (recordRatio
      (referencePointMoment P ξ p (fun (n : ℕ) x ω => X n ω x))
      (crossingEnvelope (s07CrossingQuantile P (fun n : ℕ => X n) ξ R p0) (1 - ξ*Q - η))))) :
    ∃ cstar : ℝ, 0 < cstar ∧ ∃ ns : ℕ → ℕ, StrictMono ns ∧
      Tendsto (fun i => recordRatio (referencePointMoment P ξ p (fun (n : ℕ) x ω => X n ω x))
        (crossingEnvelope (s07CrossingQuantile P (fun n : ℕ => X n) ξ R p0) (1 - ξ*Q - η))
          (ns i)) atTop atTop ∧
      ∀ i, crossingEnvelope (s07CrossingQuantile P (fun n : ℕ => X n) ξ R p0) (1 - ξ*Q - η)
          (ns i) = s07CrossingQuantile P (fun n : ℕ => X n) ξ R p0 (ns i) ∧
        cstar ≤ referencePointMoment P ξ p (fun (n : ℕ) x ω => X n ω x) (ns i) /
          s07Envelope P (fun n : ℕ => X n) ξ p Q R η p0 (ns i) ∧
        referencePointMoment P ξ p (fun (n : ℕ) x ω => X n ω x) (ns i) /
          s07Envelope P (fun n : ℕ => X n) ξ p Q R η p0 (ns i) ≤ 1 := by
  have hd0 : 0 < d := by omega
  obtain ⟨Kr, hKr, hratio⟩ := conv_envelope_ratio hd hW K h210 hRestrict hRK hRρ hSupport hOsc
    hErase hξ hR hη hp hSharpBand hp0 hp1 hθ1 hpSmall hθ hXm hHm' hFm hRate hδ0
  exact simultaneous_records hd (fun n : ℕ => X n) (fun n : ℕ => H n)
    (fun n => measurable_continuousMap_of_eval (hXm n))
    (fun n => measurable_continuousMap_of_eval (hHm' n)) G F hSplit hFR hOsc hDev hLocal
    hGrowth hBounded hSup hξ hQ hp hp8 hpQ hδ0' (by linarith) hη hSharp hRaw hMoment _
    (s07CrossingQuantile_pos hd0 (fun n x => hXm n x) hR hp0 hp1) hratio hunbdd

/-- **SV-07.14–15 in the convolution model**. -/
theorem conv_deterministic_short_bridges
    {d : ℕ} (hd : 3 ≤ d) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {ρ : Mollifier d} {H X : ℝ≥0 → Ω → C(Space d, ℝ)}
    {Fc : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X Fc) {RK Rρ : ℝ}
    (hRestrict : FineRestrictionInput P W Fc RK Rρ) (hRK : 0 ≤ RK) (hRρ : 0 < Rρ)
    (hSupport : ∀ z, Rρ ≤ ‖z‖ → ρ.1 z = 0)
    (hOsc : E21PolynomialOscillationInput P (fun n x ω => H n ω x))
    (hErase : S04WeightedErasureInput d)
    {ξ Q R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R) (hη : 0 < η) (hp : 0 < p)
    (hSharpBand : ∀ n : ℕ, IsBandVersion P W K.1 ((2 : ℝ)^n)⁻¹ 1 (fun x ω => H n ω x))
    {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+Rρ)/R⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hXm : ∀ n : ℕ, ∀ x, Measurable (fun ω => X n ω x))
    (hHm' : ∀ n : ℕ, ∀ x, Measurable (fun ω => H n ω x))
    (hFm : ∀ r : CutoffPair, ∀ x, Measurable (fun ω => Fc r ω x))
    (hRate : S04AnnularQuantileRateInput P (fun n x ω => H n ω x) ξ R (1-ξ*Q) p0)
    (hQ : 0 < Q) (hp8 : p < 1/8) {δ0 : ℝ} (hδ0 : 0 < δ0) (hδ0' : δ0 < ξ*Q - 2*p*ξ^2)
    (hLocal : E21LocalSupMomentInput P (fun k x ω => H k ω x) (fun k x ω => X k ω x))
    (hSup : S02GlobalSupMomentInput P (fun n : ℕ => H n) (fun n : ℕ => X n))
    (hRaw : S04RawCoreConstructionInput P (fun n : ℕ => H n) (fun n : ℕ => X n) ξ Q)
    (hMoment : S06ReferenceMomentInput P (fun (n : ℕ) x ω => X n ω x) ξ p Q)
    (G F : ℕ → ℕ → Ω → C(Space d, ℝ))
    (hSplit : S02ExactIndependentSplitInput P (fun (n : ℕ) x ω => X n ω x)
      (fun n ω => (X n ω).continuous) G F)
    (hFixed : S02FixedCutoffLocalMomentInput P (fun (n : ℕ) x ω => X n ω x) G)
    {V0 : Set (Space d)} (hcompact : IsCompact V0) (hinside : V0 ⊆ HigherDimLFPP.cube d) :
    (∃ k0 : ℕ, ∃ Cb : ℝ, 0 < Cb ∧ ∀ n k : ℕ, k ≤ n → k0 ≤ k →
      ∀ x ∈ V0, ∀ y ∈ V0,
      pow2 (-(k:ℝ)) ≤ dist x y → dist x y < pow2 (-(k:ℝ)+1) →
      (∫ ω, (lfppDistOn ξ (X n ω) (HigherDimLFPP.cube d) x y /
        s07Envelope P (fun n : ℕ => X n) ξ p Q R η p0 n)^p ∂P) ≤
          Cb * pow2 (-(p*(ξ*Q-δ0)-p^2*ξ^2/2)*k)) ∧
    (∃ β M : ℝ, 0 < β ∧ 0 < M ∧
      ∀ n : ℕ, ∀ x ∈ V0, ∀ y ∈ V0,
        (∫ ω, (lfppDistOn ξ (X n ω) (HigherDimLFPP.cube d) x y /
          s07Envelope P (fun n : ℕ => X n) ξ p Q R η p0 n)^p ∂P) ≤ M * (dist x y)^β) := by
  have hd0 : 0 < d := by omega
  obtain ⟨Kr, hKr, hratio⟩ := conv_envelope_ratio hd hW K h210 hRestrict hRK hRρ hSupport hOsc
    hErase hξ hR hη hp hSharpBand hp0 hp1 hθ1 hpSmall hθ hXm hHm' hFm hRate hδ0
  have hXmC := fun n : ℕ => measurable_continuousMap_of_eval (hXm n)
  have hHmC := fun n : ℕ => measurable_continuousMap_of_eval (hHm' n)
  have hc := s07CrossingQuantile_pos hd0 (P := P) (fun n x => hXm n x) hR hp0 hp1 (Y := fun n : ℕ => X n)
    (ξ := ξ)
  exact ⟨bridge_moment_ge_cutoff hd (fun n : ℕ => H n) (fun n : ℕ => X n) hHmC hXmC G F hSplit
      hFixed hξ hQ hp hp8 hδ0' hKr (show (4:ℝ) < 5 by norm_num) hLocal hSup hRaw hMoment _
      (crossingEnvelope_pos hc _) hratio hcompact hinside,
    deterministic_short_bridges hd (fun n : ℕ => H n) (fun n : ℕ => X n) hHmC hXmC G F hSplit
      hFixed hξ hQ hp hp8 hδ0' hKr hLocal hSup hRaw hMoment _ (crossingEnvelope_pos hc _) hratio
      hcompact hinside⟩

/-- **SV-07.8 in the convolution model**, with the terminal residual explicit. -/
theorem conv_tame_attachment
    {d : ℕ} (hd : 3 ≤ d) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {ρ : Mollifier d} {H X : ℝ≥0 → Ω → C(Space d, ℝ)}
    {Fc : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X Fc) {RK Rρ : ℝ}
    (hRestrict : FineRestrictionInput P W Fc RK Rρ) (hRK : 0 ≤ RK) (hRρ : 0 < Rρ)
    (hSupport : ∀ z, Rρ ≤ ‖z‖ → ρ.1 z = 0)
    (hOsc : E21PolynomialOscillationInput P (fun n x ω => H n ω x))
    (hErase : S04WeightedErasureInput d)
    {ξ Q R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R) (hη : 0 < η) (hp : 0 < p)
    (hSharpBand : ∀ n : ℕ, IsBandVersion P W K.1 ((2 : ℝ)^n)⁻¹ 1 (fun x ω => H n ω x))
    {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+Rρ)/R⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hXm : ∀ n : ℕ, ∀ x, Measurable (fun ω => X n ω x))
    (hHm' : ∀ n : ℕ, ∀ x, Measurable (fun ω => H n ω x))
    (hFm : ∀ r : CutoffPair, ∀ x, Measurable (fun ω => Fc r ω x))
    (hRate : S04AnnularQuantileRateInput P (fun n x ω => H n ω x) ξ R (1-ξ*Q) p0)
    {α : ℝ} (hα : 0 < α) (hαQ : α < Q)
    (hMoment : S06ReferenceMomentInput P (fun (n : ℕ) x ω => X n ω x) ξ p Q)
    (Wk : Set (Space d)) (C₀ : ℝ)
    (hraw : SV03RawSuccessiveMeshInput P ξ (fun n : ℕ => H n) (fun n : ℕ => X n) Wk C₀)
    (hRes : S02TerminalResidualInput P (fun n : ℕ => H n) (fun n : ℕ => X n))
    (Kwork U : Set (Space d)) (hU : IsOpen U) {Rb ρb : ℝ} (hRb : 0 < Rb) (hρb : 0 < ρb)
    (hbuf : ∀ z ∈ Kwork, ∀ y, maxDistance y z ≤ ρb →
      y ∈ U ∩ Wk ∧ y ∈ HigherDimLFPP.DGZ.cbox (0 : Space d) Rb)
    (hCenter : S05CenterBarrierInput P (fun n : ℕ => H n) α Kwork)
    {ε1 : ℝ} (hε1 : 0 < ε1) :
    ∃ err : ℕ → ℝ≥0∞, Tendsto err atTop (𝓝 0) ∧
      ∀ m n : ℕ, m ≤ n → ∀ z ∈ Kwork, ∃ E : Set Ω, MeasurableSet E ∧ P Eᶜ ≤ err m ∧
        ∀ ω ∈ E, ∀ x : Space d, maxDistance x z ≤ C₀ * rscale m →
        ∀ u : ℝ, 0 ≤ u → barrier α m n (fun k y => H k ω y) z x ≤ u →
          weightedDistanceIn ξ (X n ω) U x z ≤ ENNReal.ofReal
            (s07Envelope P (fun n : ℕ => X n) ξ p Q R η p0 n *
              Real.exp (-(ξ*Q*Real.log 2 - ε1)*m + ξ*u)) := by
  have hd0 : 0 < d := by omega
  have hc := s07CrossingQuantile_pos hd0 (P := P) (fun n x => hXm n x) hR hp0 hp1 (Y := fun n : ℕ => X n)
    (ξ := ξ)
  exact combinedEnvelope_tame_attachment hd P ξ Q p α hξ hp hα hαQ (fun n : ℕ => H n)
    (fun n : ℕ => X n) (fun n => measurable_continuousMap_of_eval (hHm' n))
    (fun n => measurable_continuousMap_of_eval (hXm n)) Wk C₀ hraw hMoment _
    (crossingEnvelope_pos hc _)
    (fun δ hδ => by
      obtain ⟨Kr, hKr, h⟩ := conv_envelope_ratio hd hW K h210 hRestrict hRK hRρ hSupport hOsc
        hErase hξ hR hη hp hSharpBand hp0 hp1 hθ1 hpSmall hθ hXm hHm' hFm hRate hδ
      exact ⟨Kr, by linarith, h⟩)
    hOsc hRes Kwork U hU hRb hρb hbuf hCenter hε1

/-- **SV-07.8 raw-chain output in the sharp model** (Prop. 3.3 in `B` units). -/
theorem sharp_raw_chain
    {d : ℕ} (hd : 3 ≤ d) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (K : NoiseKernel d)
    {Hc : ℕ → Ω → C(Space d, ℝ)} (hH : IsDyadicRealization K.1 P W (fun n x ω => Hc n ω x))
    {RK : ℝ} (hRK : ∀ x, RK ≤ ‖x‖ → K.1 x = 0)
    (hOsc : E21PolynomialOscillationInput P (fun n x ω => Hc n ω x))
    (hErase : S04WeightedErasureInput d)
    {ξ Q R p η : ℝ} (hξ : 0 < ξ) (hR : 1 ≤ R) (hη : 0 < η) (hp : 0 < p)
    {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5+RK)⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hRate : S04AnnularQuantileRateInput P (fun n x ω => Hc n ω x) ξ R (1-ξ*Q) p0)
    (hMoment : S06ReferenceMomentInput P (fun n x ω => Hc n ω x) ξ p Q)
    (Wk : Set (Space d)) (C₀ : ℝ) (hraw : SV03RawSuccessiveMeshInput P ξ Hc Hc Wk C₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∃ A > 0, ∃ E : ℕ → ℕ → Set Ω,
      (∀ m n, MeasurableSet (E m n)) ∧
      Tendsto (fun m : ℕ => ⨆ n : {n : ℕ // m ≤ n}, P (E m n)ᶜ) atTop (𝓝 0) ∧
      (∀ m n, m ≤ n → ∀ ω ∈ E m n,
        ∀ x ∈ Wk, ∀ y ∈ Wk, ∀ U : Set (Space d), IsOpen U →
        maxDistance x y ≤ C₀ * rscale m →
        (∀ k ∈ Finset.Icc m n, (tube A k {x} ∪ tube A k {y}) ⊆ U ∩ Wk) →
        weightedDistanceIn ξ (Hc n ω) U x y /
          ENNReal.ofReal (s07Envelope P Hc ξ p Q R η p0 n) ≤ ENNReal.ofReal
          (C * (∑ k ∈ Finset.Ico m n,
            (2 : ℝ) ^ (-(ξ * Q - ε) * k) * Real.exp
              (ξ * sSup ((Hc k ω) '' (tube A k {x} ∪ tube A k {y}))) +
            (2 : ℝ) ^ (-(ξ * Q - ε) * n) * Real.exp
              (ξ * sSup ((Hc n ω) '' (tube A n {x} ∪ tube A n {y})))))) := by
  have hd0 : 0 < d := by omega
  have hHm : ∀ n, Measurable (Hc n) := fun n =>
    measurable_continuousMap_of_eval (fun x => (hH.band n).measurable x)
  have hc : ∀ n, 0 < s07CrossingQuantile P Hc ξ R p0 n := s07CrossingQuantile_pos hd0
    (fun n x => (hH.band n).measurable x) (by linarith) hp0 hp1
  exact combinedEnvelope_raw_chain hd P ξ Q p hp Hc Hc hHm Wk C₀ hraw hMoment _
    (crossingEnvelope_pos hc _)
    (fun δ hδ => by
      obtain ⟨Kr, hKr, h⟩ := sharp_envelope_ratio K hd0 hH hRK hOsc hErase (p := p) (η := η)
        hξ hR hη hp0 hp1 hθ1 hpSmall hθ hRate hδ
      exact ⟨Kr, by linarith, h⟩) hε

/-- **SV-07.8 raw-chain output in the convolution model**. -/
theorem conv_raw_chain
    {d : ℕ} (hd : 3 ≤ d) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {ρ : Mollifier d} {H X : ℝ≥0 → Ω → C(Space d, ℝ)}
    {Fc : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X Fc) {RK Rρ : ℝ}
    (hRestrict : FineRestrictionInput P W Fc RK Rρ) (hRK : 0 ≤ RK) (hRρ : 0 < Rρ)
    (hSupport : ∀ z, Rρ ≤ ‖z‖ → ρ.1 z = 0)
    (hOsc : E21PolynomialOscillationInput P (fun n x ω => H n ω x))
    (hErase : S04WeightedErasureInput d)
    {ξ Q R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R) (hη : 0 < η) (hp : 0 < p)
    (hSharpBand : ∀ n : ℕ, IsBandVersion P W K.1 ((2 : ℝ)^n)⁻¹ 1 (fun x ω => H n ω x))
    {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+Rρ)/R⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hXm : ∀ n : ℕ, ∀ x, Measurable (fun ω => X n ω x))
    (hHm' : ∀ n : ℕ, ∀ x, Measurable (fun ω => H n ω x))
    (hFm : ∀ r : CutoffPair, ∀ x, Measurable (fun ω => Fc r ω x))
    (hRate : S04AnnularQuantileRateInput P (fun n x ω => H n ω x) ξ R (1-ξ*Q) p0)
    (hMoment : S06ReferenceMomentInput P (fun (n : ℕ) x ω => X n ω x) ξ p Q)
    (Wk : Set (Space d)) (C₀ : ℝ)
    (hraw : SV03RawSuccessiveMeshInput P ξ (fun n : ℕ => H n) (fun n : ℕ => X n) Wk C₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∃ A > 0, ∃ E : ℕ → ℕ → Set Ω,
      (∀ m n, MeasurableSet (E m n)) ∧
      Tendsto (fun m : ℕ => ⨆ n : {n : ℕ // m ≤ n}, P (E m n)ᶜ) atTop (𝓝 0) ∧
      (∀ m n, m ≤ n → ∀ ω ∈ E m n,
        ∀ x ∈ Wk, ∀ y ∈ Wk, ∀ U : Set (Space d), IsOpen U →
        maxDistance x y ≤ C₀ * rscale m →
        (∀ k ∈ Finset.Icc m n, (tube A k {x} ∪ tube A k {y}) ⊆ U ∩ Wk) →
        weightedDistanceIn ξ (X n ω) U x y /
          ENNReal.ofReal (s07Envelope P (fun n : ℕ => X n) ξ p Q R η p0 n) ≤ ENNReal.ofReal
          (C * (∑ k ∈ Finset.Ico m n,
            (2 : ℝ) ^ (-(ξ * Q - ε) * k) * Real.exp
              (ξ * sSup ((H k ω) '' (tube A k {x} ∪ tube A k {y}))) +
            (2 : ℝ) ^ (-(ξ * Q - ε) * n) * Real.exp
              (ξ * sSup ((X n ω) '' (tube A n {x} ∪ tube A n {y})))))) := by
  have hd0 : 0 < d := by omega
  have hc := s07CrossingQuantile_pos hd0 (P := P) (fun n x => hXm n x) hR hp0 hp1
    (Y := fun n : ℕ => X n) (ξ := ξ)
  exact combinedEnvelope_raw_chain hd P ξ Q p hp (fun n : ℕ => H n) (fun n : ℕ => X n)
    (fun n => measurable_continuousMap_of_eval (hXm n)) Wk C₀ hraw hMoment _
    (crossingEnvelope_pos hc _)
    (fun δ hδ => by
      obtain ⟨Kr, hKr, h⟩ := conv_envelope_ratio hd hW K h210 hRestrict hRK hRρ hSupport hOsc
        hErase hξ hR hη hp hSharpBand hp0 hp1 hθ1 hpSmall hθ hXm hHm' hFm hRate hδ
      exact ⟨Kr, by linarith, h⟩) hε

end PositiveQMetric

#print axioms PositiveQMetric.conv_envelope_ratio
#print axioms PositiveQMetric.conv_normalized_point_moment
#print axioms PositiveQMetric.conv_upper_comparison
#print axioms PositiveQMetric.conv_simultaneous_records
#print axioms PositiveQMetric.conv_deterministic_short_bridges
#print axioms PositiveQMetric.conv_tame_attachment
#print axioms PositiveQMetric.sharp_raw_chain
#print axioms PositiveQMetric.conv_raw_chain
