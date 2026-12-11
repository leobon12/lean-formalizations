import PositiveQMetric.S07.BridgedInputs
import PositiveQMetric.S07.B_SV0715
import PositiveQMetric.S10.Inputs
import PositiveQMetric.S07.B_Inputs

/-!
# §7 for the actual field of the paper (stationary convolution model), bridged

The convolution-model wrappers of `ConvolutionModel.lean` instantiated with the actual
fields of the paper (F-0, as in §3's `SourceBridge`): `H = sourceSharp`,
`X = sourceStationary`, fine part `sourceFine`, exact split `srcG`/`srcF`. Every §2 and §3
input is discharged by `BridgedInputs.lean` (E-21, F-0, §3 `Unconditional`); the remaining
named inputs are owned by §4 (`S04WeightedErasureInput`, `S04AnnularQuantileRateInput`,
`S04RawCoreConstructionInput`), §5 (`S05CenterBarrierInput`) and §6
(`S06ReferenceMomentInput`, `S06PointMomentRateInput`). The data hypotheses are the defining
properties of the white noise, the fine and sharp versions, and the supports of `K` and `ρ`.

The short-bridge output uses the second prover's integrable form
(`s07B_deterministic_short_bridges_integrable`), which §10 needs.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLFPP.DGZ (latPt obox cbox)
open scoped NNReal ENNReal

namespace PositiveQMetric

section Helpers

variable {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : WhiteNoiseIndex d → Ω → ℝ} {K : NoiseKernel d} {Fd : Ω → Distribution d}
  {Hs : ℝ≥0 → Space d → Ω → ℝ}

omit [NeZero d] [MeasurableSpace Ω] in
theorem hρ1 (ρ : Mollifier d) {Rρ : ℝ} (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) :
    tsupport ρ.1 ⊆ Metric.closedBall 0 (Rρ + 1) :=
  hρ.trans (Metric.closedBall_subset_closedBall (by linarith))

omit [NeZero d] in
theorem sharpBand_invPow (hH : ∀ k, IsSharpVersion P W K k (Hs k)) (n : ℕ) :
    HigherDimLFPP.IsBandVersion P W K.1 ((2 : ℝ) ^ n)⁻¹ 1
      (fun x ω => sourceSharp Hs (fun k => (hH k).continuous) (n : ℝ≥0) ω x) := by
  have h := hH (n : ℝ≥0)
  have hs : (dyadicScale (n : ℝ≥0)).1 = ((2 : ℝ) ^ n)⁻¹ := by
    rw [dyadicScale_nat, rscale, inv_pow]
  rw [IsSharpVersion, hs] at h
  exact h

theorem measX {ρ : Mollifier d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) :
    ∀ n : ℕ, ∀ x, Measurable (fun ω => sourceStationary ρ Fd (n : ℝ≥0) ω x) := fun n x =>
  (ContinuousMap.measurable_eval x).comp (measurable_sourceStationary ρ hF.measurable _)

theorem measF {ρ : Mollifier d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) :
    ∀ r : CutoffPair, ∀ x, Measurable
      (fun ω => sourceFine ρ Fd Hs (fun k => (hH k).continuous) r ω x) := fun r x =>
  (ContinuousMap.measurable_eval x).comp (measurable_sourceFine ρ hF.measurable
    (fun k => (hH k).continuous) (fun k => (hH k).measurable) r)

end Helpers

/-- **SV-07.5, actual field**: the upper ratio (7.3) of the literal envelopes. -/
theorem bridged_conv_envelope_ratio
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    (hErase : S04WeightedErasureInput d)
    {ξ Q R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R) (hη : 0 < η) (hp : 0 < p)
    {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+(Rρ+1))/R⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hRate : S04AnnularQuantileRateInput P
      (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) ξ R (1-ξ*Q) p0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ Kr : ℝ, 1 ≤ Kr ∧ ∀ t k : ℕ,
      s07Envelope P (srcX ρ Fd) ξ p Q R η p0 t /
        s07Envelope P (srcX ρ Fd) ξ p Q R η p0 (t+k) ≤ Kr * pow2 ((1-ξ*Q+δ)*k) :=
  conv_envelope_ratio hd hW K (convolutionDecompositionInput_source hW K hF ρ hH)
    (fineRestrictionInput_source hW K hF ρ hH hK (by linarith) (hρ1 ρ hρ)) hRK (by linarith)
    (mollifier_support_radius ρ hρ) (e21PolynomialOscillationInput_source hW K hH) hErase hξ hR
    hη hp (sharpBand_invPow hH) hp0 hp1 hθ1 hpSmall hθ (measX hF) (fun n x => (hH n).measurable x)
    (measF hF hH) hRate hδ

/-- **SV-07.7, actual field**: uniform normalized point moments (7.4). -/
theorem bridged_conv_normalized_point_moment {ι : Type}
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    (hErase : S04WeightedErasureInput d)
    {ξ Q R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R) (hη : 0 < η) (hp : 0 < p)
    {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+(Rρ+1))/R⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hRate : S04AnnularQuantileRateInput P
      (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) ξ R (1-ξ*Q) p0)
    (hQ : 0 < Q) (hp8 : p < 1/8) {δ0 : ℝ} (hδ0 : 0 < δ0) (hδ0' : δ0 < ξ*Q - 2*p*ξ^2)
    (hRaw : S04RawCoreConstructionInput P (srcH Hs (fun k => (hH k).continuous))
      (srcX ρ Fd) ξ Q)
    (hMoment : S06ReferenceMomentInput P (fun n x ω => srcX ρ Fd n ω x) ξ p Q)
    (Γ : E22BufferedFamily d ι) (u : ℝ) (hu : u = p ∨ u = 2*p ∨ u = 4*p) :
    ∃ M : ℝ, 0 < M ∧ ∀ (n : ℕ) (g : ι),
      Integrable (fun ω =>
        (HigherDimLFPP.lfppDistOn ξ (srcX ρ Fd n ω) (Γ.domain g) (Γ.x g) (Γ.y g) /
          s07Envelope P (srcX ρ Fd) ξ p Q R η p0 n)^u) P ∧
      (∫ ω, (HigherDimLFPP.lfppDistOn ξ (srcX ρ Fd n ω) (Γ.domain g) (Γ.x g) (Γ.y g) /
          s07Envelope P (srcX ρ Fd) ξ p Q R η p0 n)^u ∂P) ≤ M :=
  conv_normalized_point_moment hd hW K (convolutionDecompositionInput_source hW K hF ρ hH)
    (fineRestrictionInput_source hW K hF ρ hH hK (by linarith) (hρ1 ρ hρ)) hRK (by linarith)
    (mollifier_support_radius ρ hρ) (e21PolynomialOscillationInput_source hW K hH) hErase hξ hR
    hη hp (sharpBand_invPow hH) hp0 hp1 hθ1 hpSmall hθ (measX hF) (fun n x => (hH n).measurable x)
    (measF hF hH) hRate hQ hp8 hδ0 hδ0'
    (e21LocalSupMomentInput_source hW K hF ρ hH) (s02GlobalSupMomentInput_source hW K hF ρ hH)
    hRaw hMoment Γ u hu

/-- **SV-07.11, actual field**: Lemma 7.3 / (7.5). -/
theorem bridged_conv_upper_comparison
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    (hErase : S04WeightedErasureInput d)
    {ξ Q R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R) (hη : 0 < η) (hp : 0 < p)
    {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+(Rρ+1))/R⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hRate : S04AnnularQuantileRateInput P
      (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) ξ R (1-ξ*Q) p0)
    (hQ : 0 < Q) (hp8 : p < 1/8) (hpQ : 8 * p * ξ < Q) {δ0 : ℝ} (hδ0 : 0 < δ0)
    (hδ0' : δ0 < ξ*Q - 2*p*ξ^2)
    (hRaw : S04RawCoreConstructionInput P (srcH Hs (fun k => (hH k).continuous))
      (srcX ρ Fd) ξ Q)
    (hMoment : S06ReferenceMomentInput P (fun n x ω => srcX ρ Fd n ω x) ξ p Q)
    (hSharp : S06PointMomentRateInput P (srcH Hs (fun k => (hH k).continuous)) ξ p Q
      (obox (0 : Space d) (3/2)) 0 (HigherDimLFPP.e₁ d))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Kε : ℝ, 0 < Kε ∧ ∀ j m : ℕ,
      referencePointMoment P ξ p (fun n x ω => srcX ρ Fd n ω x) (j+m) ≤
        Kε * s07Envelope P (srcX ρ Fd) ξ p Q R η p0 j * pow2 (-((1 - ξ * Q) - ε) * m) :=
  conv_upper_comparison hd hW K (convolutionDecompositionInput_source hW K hF ρ hH)
    (fineRestrictionInput_source hW K hF ρ hH hK (by linarith) (hρ1 ρ hρ)) hRK (by linarith)
    (mollifier_support_radius ρ hρ) (e21PolynomialOscillationInput_source hW K hH) hErase hξ hR
    hη hp (sharpBand_invPow hH) hp0 hp1 hθ1 hpSmall hθ (measX hF) (fun n x => (hH n).measurable x)
    (measF hF hH) hRate hQ hp8 hpQ hδ0 hδ0'
    (e21LocalSupMomentInput_source hW K hF ρ hH) (s02GlobalSupMomentInput_source hW K hF ρ hH)
    hRaw hMoment _ _ (s02ExactIndependentSplitInput_source hW K hF ρ hH)
    (s02FineFiniteRangeInput_source hW K hF ρ hH hK hRρ hρ)
    (s02CoarseSharpDeviationInput_source hW K hF ρ hH hRρ hρ)
    (s02CoarseSupGrowthInput_source hW K hF ρ hH hRρ hρ)
    (s02BoundedCoarseSupInput_source hW K hF ρ hH hRρ hρ) hSharp hε

/-- **SV-07.13, actual field**: Proposition 7.4 / (7.6). -/
theorem bridged_conv_simultaneous_records
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    (hErase : S04WeightedErasureInput d)
    {ξ Q R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R) (hη : 0 < η) (hp : 0 < p)
    {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+(Rρ+1))/R⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hRate : S04AnnularQuantileRateInput P
      (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) ξ R (1-ξ*Q) p0)
    (hQ : 0 < Q) (hp8 : p < 1/8) (hpQ : 8 * p * ξ < Q) {δ0 : ℝ} (hδ0 : 0 < δ0)
    (hδ0' : δ0 < ξ*Q - 2*p*ξ^2)
    (hRaw : S04RawCoreConstructionInput P (srcH Hs (fun k => (hH k).continuous))
      (srcX ρ Fd) ξ Q)
    (hMoment : S06ReferenceMomentInput P (fun n x ω => srcX ρ Fd n ω x) ξ p Q)
    (hSharp : S06PointMomentRateInput P (srcH Hs (fun k => (hH k).continuous)) ξ p Q
      (obox (0 : Space d) (3/2)) 0 (HigherDimLFPP.e₁ d))
    (hunbdd : ¬ BddAbove (range (recordRatio
      (referencePointMoment P ξ p (fun n x ω => srcX ρ Fd n ω x))
      (crossingEnvelope (s07CrossingQuantile P (srcX ρ Fd) ξ R p0) (1 - ξ*Q - η))))) :
    ∃ cstar : ℝ, 0 < cstar ∧ ∃ ns : ℕ → ℕ, StrictMono ns ∧
      Tendsto (fun i => recordRatio (referencePointMoment P ξ p (fun n x ω => srcX ρ Fd n ω x))
        (crossingEnvelope (s07CrossingQuantile P (srcX ρ Fd) ξ R p0) (1 - ξ*Q - η))
          (ns i)) atTop atTop ∧
      ∀ i, crossingEnvelope (s07CrossingQuantile P (srcX ρ Fd) ξ R p0) (1 - ξ*Q - η)
          (ns i) = s07CrossingQuantile P (srcX ρ Fd) ξ R p0 (ns i) ∧
        cstar ≤ referencePointMoment P ξ p (fun n x ω => srcX ρ Fd n ω x) (ns i) /
          s07Envelope P (srcX ρ Fd) ξ p Q R η p0 (ns i) ∧
        referencePointMoment P ξ p (fun n x ω => srcX ρ Fd n ω x) (ns i) /
          s07Envelope P (srcX ρ Fd) ξ p Q R η p0 (ns i) ≤ 1 :=
  conv_simultaneous_records hd hW K (convolutionDecompositionInput_source hW K hF ρ hH)
    (fineRestrictionInput_source hW K hF ρ hH hK (by linarith) (hρ1 ρ hρ)) hRK (by linarith)
    (mollifier_support_radius ρ hρ) (e21PolynomialOscillationInput_source hW K hH) hErase hξ hR
    hη hp (sharpBand_invPow hH) hp0 hp1 hθ1 hpSmall hθ (measX hF) (fun n x => (hH n).measurable x)
    (measF hF hH) hRate hQ hp8 hpQ hδ0 hδ0'
    (e21LocalSupMomentInput_source hW K hF ρ hH) (s02GlobalSupMomentInput_source hW K hF ρ hH)
    hRaw hMoment _ _ (s02ExactIndependentSplitInput_source hW K hF ρ hH)
    (s02FineFiniteRangeInput_source hW K hF ρ hH hK hRρ hρ)
    (s02CoarseSharpDeviationInput_source hW K hF ρ hH hRρ hρ)
    (s02CoarseSupGrowthInput_source hW K hF ρ hH hRρ hρ)
    (s02BoundedCoarseSupInput_source hW K hF ρ hH hRρ hρ) hSharp hunbdd

/-- **SV-07.14–15, actual field**: the at-or-above-cutoff bridge estimate, and Lemma 7.5 /
(7.7) with integrability (the form used by §10). -/
theorem bridged_conv_deterministic_short_bridges
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    (hErase : S04WeightedErasureInput d)
    {ξ Q R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R) (hη : 0 < η) (hp : 0 < p)
    {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+(Rρ+1))/R⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hRate : S04AnnularQuantileRateInput P
      (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) ξ R (1-ξ*Q) p0)
    (hQ : 0 < Q) (hp8 : p < 1/8) {δ0 : ℝ} (hδ0 : 0 < δ0) (hδ0' : δ0 < ξ*Q - 2*p*ξ^2)
    (hRaw : S04RawCoreConstructionInput P (srcH Hs (fun k => (hH k).continuous))
      (srcX ρ Fd) ξ Q)
    (hMoment : S06ReferenceMomentInput P (fun n x ω => srcX ρ Fd n ω x) ξ p Q)
    {V0 : Set (Space d)} (hcompact : IsCompact V0) (hinside : V0 ⊆ HigherDimLFPP.cube d) :
    (∃ k0 : ℕ, ∃ Cb : ℝ, 0 < Cb ∧ ∀ n k : ℕ, k ≤ n → k0 ≤ k →
      ∀ x ∈ V0, ∀ y ∈ V0,
      pow2 (-(k:ℝ)) ≤ dist x y → dist x y < pow2 (-(k:ℝ)+1) →
      (∫ ω, (HigherDimLFPP.lfppDistOn ξ (srcX ρ Fd n ω) (HigherDimLFPP.cube d) x y /
        s07Envelope P (srcX ρ Fd) ξ p Q R η p0 n)^p ∂P) ≤
          Cb * pow2 (-(p*(ξ*Q-δ0)-p^2*ξ^2/2)*k)) ∧
    (∃ M β : ℝ, 0 ≤ M ∧ 0 < β ∧
      ∀ n : ℕ, ∀ x ∈ V0, ∀ y ∈ V0,
        Integrable (fun ω => (HigherDimLFPP.lfppDistOn ξ (srcX ρ Fd n ω)
          (HigherDimLFPP.cube d) x y / s07Envelope P (srcX ρ Fd) ξ p Q R η p0 n)^p) P ∧
        (∫ ω, (HigherDimLFPP.lfppDistOn ξ (srcX ρ Fd n ω) (HigherDimLFPP.cube d) x y /
          s07Envelope P (srcX ρ Fd) ξ p Q R η p0 n)^p ∂P) ≤ M * ‖x - y‖^β) := by
  have hd0 : 0 < d := by omega
  obtain ⟨Kr, hKr, hratio⟩ := bridged_conv_envelope_ratio hd hW K hF ρ hH hK hRK hRρ hρ hErase
    hξ hR hη hp hp0 hp1 hθ1 hpSmall hθ hRate hδ0
  have hc := s07CrossingQuantile_pos hd0 (P := P) (fun n x => measX (ρ := ρ) hF n x) hR hp0 hp1
    (Y := srcX ρ Fd) (ξ := ξ)
  have hHm : ∀ n, Measurable (srcH Hs (fun k => (hH k).continuous) n) := fun n =>
    measurable_continuousMap_of_eval (fun x => (hH n).measurable x)
  have hXm : ∀ n, Measurable (srcX ρ Fd n) := fun n =>
    measurable_sourceStationary ρ hF.measurable _
  have hFixed := s02FixedCutoffLocalMomentInput_source hW K hF ρ hH hRρ hρ
  have hSplit := s02ExactIndependentSplitInput_source hW K hF ρ hH
  refine ⟨(conv_deterministic_short_bridges hd hW K (convolutionDecompositionInput_source hW K hF ρ hH)
    (fineRestrictionInput_source hW K hF ρ hH hK (by linarith) (hρ1 ρ hρ)) hRK (by linarith)
    (mollifier_support_radius ρ hρ) (e21PolynomialOscillationInput_source hW K hH) hErase hξ hR
    hη hp (sharpBand_invPow hH) hp0 hp1 hθ1 hpSmall hθ (measX hF) (fun n x => (hH n).measurable x)
    (measF hF hH) hRate hQ hp8 hδ0 hδ0'
    (e21LocalSupMomentInput_source hW K hF ρ hH) (s02GlobalSupMomentInput_source hW K hF ρ hH)
    hRaw hMoment _ _ hSplit hFixed hcompact hinside).1, ?_⟩
  exact s07B_deterministic_short_bridges_integrable hd (srcH Hs (fun k => (hH k).continuous))
    (srcX ρ Fd) hHm hXm _ _ hSplit hFixed hξ hQ hp hp8 hδ0' hKr
    (e21LocalSupMomentInput_source hW K hF ρ hH) (s02GlobalSupMomentInput_source hW K hF ρ hH)
    hRaw hMoment _ (crossingEnvelope_pos hc _) hratio V0 hcompact hinside

/-- **SV-07.8, actual field**: the raw chain (Proposition 3.3) in `B` units, on the working
box `cbox z₀ R₀`, with `C₀ = 1`. -/
theorem bridged_conv_raw_chain
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    (hErase : S04WeightedErasureInput d)
    {ξ Q R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R) (hη : 0 < η) (hp : 0 < p)
    {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+(Rρ+1))/R⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hRate : S04AnnularQuantileRateInput P
      (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) ξ R (1-ξ*Q) p0)
    (hMoment : S06ReferenceMomentInput P (fun n x ω => srcX ρ Fd n ω x) ξ p Q)
    (z₀ : Space d) (R₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∃ A > 0, ∃ E : ℕ → ℕ → Set Ω,
      (∀ m n, MeasurableSet (E m n)) ∧
      Tendsto (fun m : ℕ => ⨆ n : {n : ℕ // m ≤ n}, P (E m n)ᶜ) atTop (𝓝 0) ∧
      (∀ m n, m ≤ n → ∀ ω ∈ E m n,
        ∀ x ∈ cbox z₀ R₀, ∀ y ∈ cbox z₀ R₀, ∀ U : Set (Space d), IsOpen U →
        maxDistance x y ≤ 1 * rscale m →
        (∀ k ∈ Finset.Icc m n, (tube A k {x} ∪ tube A k {y}) ⊆ U ∩ cbox z₀ R₀) →
        weightedDistanceIn ξ (srcX ρ Fd n ω) U x y /
          ENNReal.ofReal (s07Envelope P (srcX ρ Fd) ξ p Q R η p0 n) ≤ ENNReal.ofReal
          (C * (∑ k ∈ Finset.Ico m n,
            (2 : ℝ) ^ (-(ξ * Q - ε) * k) * Real.exp
              (ξ * sSup ((srcH Hs (fun k => (hH k).continuous) k ω) ''
                (tube A k {x} ∪ tube A k {y}))) +
            (2 : ℝ) ^ (-(ξ * Q - ε) * n) * Real.exp
              (ξ * sSup ((srcX ρ Fd n ω) '' (tube A n {x} ∪ tube A n {y})))))) :=
  conv_raw_chain hd hW K (convolutionDecompositionInput_source hW K hF ρ hH)
    (fineRestrictionInput_source hW K hF ρ hH hK (by linarith) (hρ1 ρ hρ)) hRK (by linarith)
    (mollifier_support_radius ρ hρ) (e21PolynomialOscillationInput_source hW K hH) hErase hξ hR
    hη hp (sharpBand_invPow hH) hp0 hp1 hθ1 hpSmall hθ (measX hF) (fun n x => (hH n).measurable x)
    (measF hF hH) hRate hMoment (cbox z₀ R₀) 1
    (s07_sv03RawSuccessiveMeshInput_source hd hW K hF ρ hH hK hRρ hρ z₀ R₀ hξ) hε

/-- **SV-07.8, actual field**: tame attachment (Lemma 5.5 with `B` and `Q`), on the working
box `cbox z₀ R₀` with `C₀ = 1`; only the §5 center-barrier input and the §6 moment input
remain. -/
theorem bridged_conv_tame_attachment
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    (hErase : S04WeightedErasureInput d)
    {ξ Q R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R) (hη : 0 < η) (hp : 0 < p)
    {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+(Rρ+1))/R⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hRate : S04AnnularQuantileRateInput P
      (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) ξ R (1-ξ*Q) p0)
    {α : ℝ} (hα : 0 < α) (hαQ : α < Q)
    (hMoment : S06ReferenceMomentInput P (fun n x ω => srcX ρ Fd n ω x) ξ p Q)
    (z₀ : Space d) (R₀ : ℝ)
    (Kwork U : Set (Space d)) (hU : IsOpen U) {Rb ρb : ℝ} (hRb : 0 < Rb) (hρb : 0 < ρb)
    (hbuf : ∀ z ∈ Kwork, ∀ y, maxDistance y z ≤ ρb →
      y ∈ U ∩ cbox z₀ R₀ ∧ y ∈ cbox (0 : Space d) Rb)
    (hCenter : S05CenterBarrierInput P (srcH Hs (fun k => (hH k).continuous)) α Kwork)
    {ε1 : ℝ} (hε1 : 0 < ε1) :
    ∃ err : ℕ → ℝ≥0∞, Tendsto err atTop (𝓝 0) ∧
      ∀ m n : ℕ, m ≤ n → ∀ z ∈ Kwork, ∃ E : Set Ω, MeasurableSet E ∧ P Eᶜ ≤ err m ∧
        ∀ ω ∈ E, ∀ x : Space d, maxDistance x z ≤ 1 * rscale m →
        ∀ u : ℝ, 0 ≤ u →
          barrier α m n (fun k y => srcH Hs (fun k => (hH k).continuous) k ω y) z x ≤ u →
          weightedDistanceIn ξ (srcX ρ Fd n ω) U x z ≤ ENNReal.ofReal
            (s07Envelope P (srcX ρ Fd) ξ p Q R η p0 n *
              Real.exp (-(ξ*Q*Real.log 2 - ε1)*m + ξ*u)) :=
  conv_tame_attachment hd hW K (convolutionDecompositionInput_source hW K hF ρ hH)
    (fineRestrictionInput_source hW K hF ρ hH hK (by linarith) (hρ1 ρ hρ)) hRK (by linarith)
    (mollifier_support_radius ρ hρ) (e21PolynomialOscillationInput_source hW K hH) hErase hξ hR
    hη hp (sharpBand_invPow hH) hp0 hp1 hθ1 hpSmall hθ (measX hF) (fun n x => (hH n).measurable x)
    (measF hF hH) hRate hα hαQ hMoment (cbox z₀ R₀) 1
    (s07_sv03RawSuccessiveMeshInput_source hd hW K hF ρ hH hK hRρ hρ z₀ R₀ hξ)
    (s02TerminalResidualInput_source hW K hF ρ hH) Kwork U hU hRb hρb hbuf hCenter hε1

/-- **§10 form of SV-07.4** (`S07CrossingLargeGapInput`, `S10/Inputs.lean`) for the actual
field: the large-gap lower bound (7.2) of the literal crossing quantiles. -/
theorem bridged_conv_crossingLargeGapInput
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    (hErase : S04WeightedErasureInput d)
    {ξ Q R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R) (hη : 0 < η) (hp : 0 < p)
    {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+(Rρ+1))/R⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hRate : S04AnnularQuantileRateInput P
      (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) ξ R (1-ξ*Q) p0)
    :
    S07CrossingLargeGapInput (s07CrossingQuantile P (srcX ρ Fd) ξ R p0) (1 - ξ * Q) := by
  intro δ hδ
  have hd0 : 0 < d := by omega
  obtain ⟨M, hM⟩ := S07.crossing_quantile_large_gap hW K hd0
    (convolutionDecompositionInput_source hW K hF ρ hH)
    (fineRestrictionInput_source hW K hF ρ hH hK (by linarith) (hρ1 ρ hρ)) hRK (by linarith)
    (mollifier_support_radius ρ hρ) (e21PolynomialOscillationInput_source hW K hH) hErase hξ hR
    (sharpBand_invPow hH) hp0 hp1 hθ1 hpSmall hθ (measX hF) (measF hF hH) hRate hδ
  refine ⟨M, fun s m hm => ?_⟩
  have h := hM s m hm
  exact h

/-- **§10 form of SV-07.13** (`S07SimultaneousRecordsInput`) for the actual field. -/
theorem bridged_conv_simultaneousRecordsInput
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    (hErase : S04WeightedErasureInput d)
    {ξ Q R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R) (hη : 0 < η) (hp : 0 < p)
    {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+(Rρ+1))/R⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hRate : S04AnnularQuantileRateInput P
      (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) ξ R (1-ξ*Q) p0)

    (hQ : 0 < Q) (hp8 : p < 1/8) (hpQ : 8 * p * ξ < Q) {δ0 : ℝ} (hδ0 : 0 < δ0)
    (hδ0' : δ0 < ξ*Q - 2*p*ξ^2)
    (hRaw : S04RawCoreConstructionInput P (srcH Hs (fun k => (hH k).continuous))
      (srcX ρ Fd) ξ Q)
    (hMoment : S06ReferenceMomentInput P (fun n x ω => srcX ρ Fd n ω x) ξ p Q)
    (hSharp : S06PointMomentRateInput P (srcH Hs (fun k => (hH k).continuous)) ξ p Q
      (obox (0 : Space d) (3/2)) 0 (HigherDimLFPP.e₁ d)) :
    S07SimultaneousRecordsInput (referencePointMoment P ξ p (fun n x ω => srcX ρ Fd n ω x))
      (s07CrossingQuantile P (srcX ρ Fd) ξ R p0) (1 - ξ * Q - η) := fun hunbdd =>
  bridged_conv_simultaneous_records hd hW K hF ρ hH hK hRK hRρ hρ hErase hξ hR hη hp hp0 hp1 hθ1 hpSmall hθ hRate hQ hp8 hpQ hδ0 hδ0' hRaw hMoment hSharp hunbdd

/-- **§10 form of SV-07.15** (`S07ShortBridgeInput`) for the actual field: (7.7) with
integrability, for `D n ω x y = Dₙ(x,y;B₂)` and `B = s07Envelope`. -/
theorem bridged_conv_shortBridgeInput
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    (hErase : S04WeightedErasureInput d)
    {ξ Q R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R) (hη : 0 < η) (hp : 0 < p)
    {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+(Rρ+1))/R⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hRate : S04AnnularQuantileRateInput P
      (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) ξ R (1-ξ*Q) p0)

    (hQ : 0 < Q) (hp8 : p < 1/8) {δ0 : ℝ} (hδ0 : 0 < δ0) (hδ0' : δ0 < ξ*Q - 2*p*ξ^2)
    (hRaw : S04RawCoreConstructionInput P (srcH Hs (fun k => (hH k).continuous))
      (srcX ρ Fd) ξ Q)
    (hMoment : S06ReferenceMomentInput P (fun n x ω => srcX ρ Fd n ω x) ξ p Q) :
    S07ShortBridgeInput P
      (fun n ω x y => HigherDimLFPP.lfppDistOn ξ (srcX ρ Fd n ω) (HigherDimLFPP.cube d) x y)
      (s07Envelope P (srcX ρ Fd) ξ p Q R η p0) (HigherDimLFPP.cube d) p := by
  intro V0 hV0 hsub
  exact (bridged_conv_deterministic_short_bridges hd hW K hF ρ hH hK hRK hRρ hρ hErase hξ hR hη hp
    hp0 hp1 hθ1 hpSmall hθ hRate hQ hp8 hδ0 hδ0' hRaw hMoment hV0 hsub).2

/-- The second prover's input `S0711UpperComparisonInput` (`S07/B_Inputs.lean`) for the actual
field, from `bridged_conv_upper_comparison`. -/
theorem bridged_conv_s0711UpperComparisonInput
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    (hErase : S04WeightedErasureInput d)
    {ξ Q R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R) (hη : 0 < η) (hp : 0 < p)
    {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+(Rρ+1))/R⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hRate : S04AnnularQuantileRateInput P
      (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) ξ R (1-ξ*Q) p0)

    (hQ : 0 < Q) (hp8 : p < 1/8) (hpQ : 8 * p * ξ < Q) {δ0 : ℝ} (hδ0 : 0 < δ0)
    (hδ0' : δ0 < ξ*Q - 2*p*ξ^2)
    (hRaw : S04RawCoreConstructionInput P (srcH Hs (fun k => (hH k).continuous))
      (srcX ρ Fd) ξ Q)
    (hMoment : S06ReferenceMomentInput P (fun n x ω => srcX ρ Fd n ω x) ξ p Q)
    (hSharp : S06PointMomentRateInput P (srcH Hs (fun k => (hH k).continuous)) ξ p Q
      (obox (0 : Space d) (3/2)) 0 (HigherDimLFPP.e₁ d)) :
    S0711UpperComparisonInput P (fun n x ω => srcX ρ Fd n ω x) ξ p Q R η p0 := by
  intro ε hε
  exact bridged_conv_upper_comparison hd hW K hF ρ hH hK hRK hRρ hρ hErase hξ hR hη hp hp0 hp1
    hθ1 hpSmall hθ hRate hQ hp8 hpQ hδ0 hδ0' hRaw hMoment hSharp hε

end PositiveQMetric

#print axioms PositiveQMetric.bridged_conv_envelope_ratio
#print axioms PositiveQMetric.bridged_conv_normalized_point_moment
#print axioms PositiveQMetric.bridged_conv_upper_comparison
#print axioms PositiveQMetric.bridged_conv_simultaneous_records
#print axioms PositiveQMetric.bridged_conv_deterministic_short_bridges
#print axioms PositiveQMetric.bridged_conv_raw_chain
#print axioms PositiveQMetric.bridged_conv_tame_attachment
#print axioms PositiveQMetric.bridged_conv_crossingLargeGapInput
#print axioms PositiveQMetric.bridged_conv_simultaneousRecordsInput
#print axioms PositiveQMetric.bridged_conv_shortBridgeInput
#print axioms PositiveQMetric.bridged_conv_s0711UpperComparisonInput
