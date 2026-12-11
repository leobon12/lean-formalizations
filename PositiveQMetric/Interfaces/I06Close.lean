import PositiveQMetric.Interfaces.I06CloseTransfer
import PositiveQMetric.S10.InverseGeneral
import PositiveQMetric.Bridges.F0.S03

/-!
# I06 closed through §10

`I06CloseTransfer.lean` proves the stationary-to-pinned adapter of audit finding
XR-F01: the four pinned I06 inputs follow from Theorem 11.1 items 1–3 in stationary
units (`I06StationaryOutput`). Here that stationary output is assembled for the actual
stationary convolution field from §10's theorems.

* **SV-10.11 (every annulus, every order) is derived** from §10's
  `s10_real_inverse_moment_gen` (`S10/InverseGeneral.lean`) for the actual field
  (`sourceStationary ρ F`), with the exact split (2.10) proved by F-0
  (`Bridges.ConvolutionDecompositionInput_holds`), sharp versions from
  `exists_sharpVersion`, and measurability and the mollifier support radius proved
  here.
* **Carried** (`I06Section10Input`), for the actual field of every white noise:
  §10's own named inputs `E21RealDepthSupMomentInput` (Lemma 2.5(1) at real depth) and
  `S05InverseCrossingTailInput` (Lemma 5.2) for every thin shell about `0`; and the §10
  outputs that §10 has proved only for abstract objects, not yet for the actual
  field: SV-10.8 (`b_n ≤ K C_n` and the integer ratios), SV-10.10 (fractional bridge)
  and SV-10.12 (endpoint moments for every connected open domain).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric TopologicalSpace
open scoped ENNReal NNReal

namespace PositiveQMetric.Interfaces

open Assembly HigherDimLQGMetric.DGZ

/-- **The §5/§10 results carried by the closed form of I06**, for the actual
stationary convolution field `X_t = sourceStationary ρ F t` (the mollification of the
fine field `F = H_{0,∞}`) and the sharp fields `H_t` of every white noise, kernel,
fine version and family of sharp versions, under the standing hypotheses `Q > 0`
and I02.

1. `E21RealDepthSupMomentInput` (§10's input; producer E-21, Lemma 2.5(1) at every
   real depth) for the sharp fields.
2. One positive normalizer `b` (for §10, the stationary point quantile `b_t`) and the
   lower crossing envelope `C_n` of (5.2), with:
   * `S05InverseCrossingTailInput` (§10's input; producer §5, Lemma 5.2 / (5.5)) for
     every fixed thin cubical shell about `0`;
   * SV-10.8, `b_n ≤ K C_n` (the upper half of `b_n ≍ C_n`) and (11.1) at integers;
   * SV-10.10, the fractional bridge `k b_n ≤ b_{n+θ} ≤ K b_n`;
   * SV-10.12 for every connected open domain.
§10 proves SV-10.8, SV-10.10 and SV-10.12 in `S10/BoundedComparison.lean`,
`S10/FractionalConcrete.lean` and `S10/EndpointMoments.lean`/`EndpointConcrete.lean`
for abstract objects or for the reference domain; their instantiation for the actual
field (Theorem 10.3's premises: SV-10.6 data, Proposition 7.4, Lemma 7.5) is the
remaining §10 work. -/
def I06Section10Input (p : Parameters) : Prop :=
  letI : NeZero p.d := ⟨by have := p.dimension; omega⟩
  0 < Q p → ExponentStatement p →
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex p.d → Ω → ℝ},
    IsWhiteNoise P W → ∀ (K : NoiseKernel p.d) (F : Ω → Distribution p.d)
      (Hs : ℝ≥0 → Space p.d → Ω → ℝ) (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ F)
      (hH : ∀ k, IsSharpVersion P W K k (Hs k)),
      E21RealDepthSupMomentInput P (sourceSharp Hs fun k => (hH k).continuous) ∧
      ∃ (b : ℝ≥0 → ℝ) (Cn : ℕ → ℝ), (∀ t, 0 < b t) ∧ (∀ n, 0 < Cn n) ∧
        (∀ A₁ A₂ : ℝ, 0 < A₂ → A₂ < A₁ → S05InverseCrossingTailInput P
          (fun n ω => acrossDist p.ξ.1 (sourceStationary p.ρ F n ω) 0 A₁ A₂) Cn) ∧
        (∃ Kc : ℝ, 0 < Kc ∧ ∀ n : ℕ, b n ≤ Kc * Cn n) ∧
        S10StationaryIntegerRatios p b ∧ S10StationaryFractionalBridge b ∧
        S10StationaryEndpointMoments p P F b

/-- A support radius for the mollifier in the form §10 uses. -/
theorem i06_mollifier_radius {d : ℕ} (ρ : Mollifier d) :
    ∃ Rρ : ℝ, 0 < Rρ ∧ ∀ z, Rρ ≤ ‖z‖ → ρ.1 z = 0 := by
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall (0 : Space d)).1
    ρ.1.hasCompactSupport.isCompact.isBounded
  refine ⟨max R 0 + 1, by positivity, fun z hz => ?_⟩
  apply image_eq_zero_of_notMem_tsupport
  intro hz'
  have := mem_closedBall_zero_iff.mp (hR hz')
  linarith [le_max_left R 0]

/-- **SV-10.11 for the actual stationary field, every annulus and order**, from
§10's `s10_real_inverse_moment_gen`. -/
theorem i06_stationary_inverse_of_s10 (p : Parameters) [NeZero p.d]
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex p.d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel p.d)
    {F : Ω → Distribution p.d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ F)
    {Hs : ℝ≥0 → Space p.d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    (hE21 : E21RealDepthSupMomentInput P (sourceSharp Hs fun k => (hH k).continuous))
    (b : ℝ≥0 → ℝ) (hb : ∀ t, 0 < b t) (Cn : ℕ → ℝ) (hCn : ∀ n, 0 < Cn n)
    (htail : ∀ A₁ A₂ : ℝ, 0 < A₂ → A₂ < A₁ → S05InverseCrossingTailInput P
      (fun n ω => acrossDist p.ξ.1 (sourceStationary p.ρ F n ω) 0 A₁ A₂) Cn)
    (hbC : ∃ Kc : ℝ, 0 < Kc ∧ ∀ n : ℕ, b n ≤ Kc * Cn n)
    (hfrac : S10StationaryFractionalBridge b) :
    S10StationaryInverseCrossing p P F b := by
  have hd : 0 < p.d := by have := p.dimension; omega
  obtain ⟨Kc, hKc, hbCn⟩ := hbC
  obtain ⟨kf, Kf, hkf, hKf, hf⟩ := hfrac
  obtain ⟨Rρ, hRρ, hSupport⟩ := i06_mollifier_radius p.ρ
  have h210 := Bridges.ConvolutionDecompositionInput_holds hW K hF p.ρ hH
  have hXm : ∀ t : ℝ≥0, ∀ x, Measurable (fun ω => sourceStationary p.ρ F t ω x) :=
    fun t x => (ContinuousMap.measurable_eval x).comp
      (measurable_sourceStationary p.ρ hF.measurable t)
  have hHm : ∀ t : ℝ≥0, ∀ x, Measurable
      (fun ω => sourceSharp Hs (fun k => (hH k).continuous) t ω x) :=
    fun t x => (hH t).measurable x
  have hFm : ∀ r : CutoffPair, ∀ x, Measurable
      (fun ω => sourceFine p.ρ F Hs (fun k => (hH k).continuous) r ω x) :=
    fun r x => (ContinuousMap.measurable_eval x).comp (measurable_sourceFine p.ρ hF.measurable
      (fun k => (hH k).continuous) (fun k => (hH k).measurable) r)
  intro A q hq
  have hri : 0 < A.inner.1 := A.inner.2
  obtain ⟨K₀, hK₀, hKr⟩ := s10_exists_thin_count hri A.lt
  obtain ⟨Kq, hKq, hbound⟩ := s10_real_inverse_moment_gen hd h210 hRρ hSupport hXm hHm hFm
    hE21 p.ξ.2 A.center hri hK₀ hKr Cn hCn
    (fun j _ => htail _ _ (by unfold s10GenInner; positivity) (s10Gen_lt hri hK₀ hKr j))
    b hb hKf hKc (fun n θ hθ => (hf n θ hθ).2) hbCn hq
  refine ⟨Kq, hKq, fun t => le_trans (le_of_eq ?_) (hbound t)⟩
  refine lintegral_congr fun ω => ?_
  have hpos : 0 < acrossDist p.ξ.1 (sourceStationary p.ρ F t ω) A.center A.outer.1 A.inner.1 :=
    acrossDist_pos hd (sourceStationary p.ρ F t ω).continuous hri.le A.lt
  rw [ENNReal.ofReal_div_of_pos hpos]
  rfl

/-- **The stationary §10 output, assembled for the actual field** from
`I06Section10Input` (SV-10.11 derived; the rest carried). -/
theorem i06_stationaryOutput_of_s10 (p : Parameters) (hQ : 0 < Q p)
    (hexp : ExponentStatement p) (hs10 : I06Section10Input p) :
    I06StationaryOutput p := by
  have hNZ : NeZero p.d := ⟨by have := p.dimension; omega⟩
  intro Ω _ P W hW K F hF
  have := hW.isProbabilityMeasure
  choose Hs hHs using fun k : ℝ≥0 => exists_sharpVersion hW K k
  obtain ⟨hE21, b, Cn, hb, hCn, htail, hbC, hrat, hfrac, hend⟩ :=
    hs10 hQ hexp hW K F Hs hF hHs
  exact ⟨b, hb, hrat, hfrac,
    i06_stationary_inverse_of_s10 p hW K hF hHs hE21 b hb Cn hCn htail hbC hfrac, hend⟩

/-- **I06 closed through §10.** The same conclusion as `i06_holds`
(`QuantitativeOutputStatement p` under `0 < Q p`); its four pinned inputs are replaced
by the §5/§10 results they rest on (`I06Section10Input`). The stationary-to-pinned
transfer (XR-F01) is proved in `I06CloseTransfer.lean`, and SV-10.11 for every
annulus is derived from §10 above. -/
theorem i06_holds_closed (p : Parameters) (hQ : 0 < Q p)
    (section10 : I06Section10Input p) : QuantitativeOutputStatement p := by
  intro h1 h2 h3 h4 h5
  exact i06_holds_of_stationary p hQ (i06_stationaryOutput_of_s10 p hQ h2 section10)
    h1 h2 h3 h4 h5

end PositiveQMetric.Interfaces
