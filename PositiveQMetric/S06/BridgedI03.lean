import PositiveQMetric.S06.BridgedProposition62
import PositiveQMetric.Interfaces.I03Inputs

/-!
# I03's `S06AnnularPointExponentInput` from the bridged Proposition 6.2

Interface I03 (`Interfaces/I03Inputs.lean`) consumes Proposition 6.2 in the form
`S06AnnularPointExponentInput p`: for every realization `Y` of the sharp field and every limit
`γ` of the normalized log reference medians with `(1+γ)/ξ > 0`, `annularQ K ξ = (1+γ)/ξ`.
`s06_annularPointExponentInput` proves it from `s06_proposition62_bridged`, with:

* `Qp = (1+γ)/ξ`; the upper point rate (Lemma 4.1, (4.3)) from the given limit;
* `Qa ≤ Qp` from §4's `annularQ_le_upperPointQ` (with §4's `sharp_point_quantile_tendsto`
  identifying the two point exponents);
* three remaining Parameters-level inputs, stated for every realization:
  `S02SharpCoordinateRealizationInput` (F-0: the Cameron–Martin coordinate realization),
  `S04S05SharpAttachmentInput` (§4: Lemma 4.5 and the raw chain (4.12); §2 (2.14) tube
  oscillation, through PR-SV-05-B), `S05SharpLemma54Input` (§5: Lemma 5.4 in the source form,
  PR-SV-05-B's `lemma54_sharp`).
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Filter Topology
open HigherDimLFPP HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

open Interfaces Assembly

/-- The continuous sharp field of a dyadic realization. -/
abbrev s06SharpOf {d : ℕ} {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} {Y : ℕ → Space d → Ω → ℝ}
    (hY : IsDyadicRealization K.1 P W Y) : ℕ → Ω → C(Space d, ℝ) :=
  sharpPointField Y (dyadicRealization_continuous hY)

/-- Producing step SV-02.1 / F-0 (see `S02CoordinateRealizationInput`), for every dyadic
realization of the sharp field: the coordinate realization covariant under finite
Cameron–Martin shifts. Owner: F-0 (`PositiveQMetric/Bridges/F0/`). -/
def S02SharpCoordinateRealizationInput (p : Parameters) : Prop :=
  ∀ (K : NoiseKernel p.d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex p.d → Ω → ℝ} {Y : ℕ → Space p.d → Ω → ℝ}
    (hY : IsDyadicRealization K.1 P W Y),
    ∃ qk : ℕ → C(Space p.d, WhiteNoiseIndex p.d),
      S02CoordinateRealizationInput P W K qk (s06SharpOf hY) (s06SharpOf hY)

/-- Producing steps SV-04.15 (Lemma 4.5, (4.10)–(4.11)), SV-04.17 ((4.12), the simultaneous raw
chain) and SV-02.6 ((2.14), polynomial-tube oscillation), as used by Lemmas 5.1 and 5.5 in the
proof of Proposition 6.2, for every dyadic realization and the reference median `bₙ`: a point
moment maximum `A` with the growth bounds, and the raw chain with tube suprema `S` for the point
envelope of `A`, with `Qp = (1+γ)/ξ`. Owners: PR-SV-04 (Lemma 4.5, (4.12)), PR-SV-05-B (the
(2.14) bridge from E-21). -/
def S04S05SharpAttachmentInput (p : Parameters) : Prop :=
  ∀ (K : NoiseKernel p.d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex p.d → Ω → ℝ} {Y : ℕ → Space p.d → Ω → ℝ}
    (hY : IsDyadicRealization K.1 P W Y) (γ : ℝ),
    Tendsto (fun n : ℕ => Real.log (LQGMetric.lowerQuantile
        (P.map fun ω => HigherDimLFPP.lfppDistance p.d p.ξ.1 (fun z => Y n z ω)) 2⁻¹) /
          Real.log 2 / n) atTop (𝓝 γ) →
    ∃ A : ℕ → ℝ, (∀ n, 0 < A n) ∧
      (∃ pm qm : ℝ, 0 < pm ∧ qm < 1 ∧
        PointMomentGrowthInput (s06_sharpReference P p.ξ.1 (s06SharpOf hY) (1 / 2)) A
          (1 - p.ξ.1 * ((1 + γ) / p.ξ.1)) pm qm) ∧
      ∃ S : ℕ → Ω → Space p.d → Space p.d → ℝ,
        RawChainInput P (fun n ω x y =>
            (weightedDistanceIn p.ξ.1 (s06SharpOf hY n ω) (obox (0 : Space p.d) 3) x y).toReal)
          (fun e n => pointMomentEnvelope A (1 - p.ξ.1 * ((1 + γ) / p.ξ.1)) e n) S
          (s06Near (12 * p.d)) p.ξ.1 ((1 + γ) / p.ξ.1) ∧
        TubeOscillationInput P (fun k x ω => Y k x ω) S (s06Near (12 * p.d))

/-- Producing step SV-05.13 (Lemma 5.4, source form, for the `4d` slabs of SV-06.12), for every
dyadic realization: a low crossing level `p₀` for which Lemma 5.4 holds at every admissible barrier
slope and tolerance. Owner: PR-SV-05-B (`lemma54_sharp`); or PR-SV-05's
`lemma54_cheap_arms_averaged_barrier` with its §2 inputs (`s06_lemma54Source_of_lemma54`). -/
def S05SharpLemma54Input (p : Parameters) : Prop :=
  ∀ (K : NoiseKernel p.d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex p.d → Ω → ℝ} {Y : ℕ → Space p.d → Ω → ℝ}
    (hY : IsDyadicRealization K.1 P W Y),
    ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ < 1 ∧ ∀ alpha : ℝ, 0 ≤ alpha →
      0 < 1 + p.ξ.1 * alpha - p.ξ.1 * annularQ K p.ξ.1 → ∀ eps : ℝ, 0 < eps →
      ∀ l : Fin p.d × Bool × Bool, S05Lemma54SourceInput P (s06SharpOf hY) Y p.ξ.1
        (annularQ K p.ξ.1) p₀ 1 2 l.1 (s06SlabLo l.2.1 l.2.2) (s06SlabHi l.2.1 l.2.2) alpha
        (3 / 2) eps

theorem s06_isSharpVersion_of_dyadic {d : ℕ} {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {Y : ℕ → Space d → Ω → ℝ}
    (hY : IsDyadicRealization K.1 P W Y) (k : ℕ) :
    IsSharpVersion P W K (k : ℝ≥0) (fun x ω => s06SharpOf hY k ω x) := by
  have hs : (dyadicScale (k : ℝ≥0)).1 = (2 : ℝ)⁻¹ ^ k := by
    simp only [dyadicScale, NNReal.coe_natCast, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_natCast, inv_pow]
  change HigherDimLFPP.IsBandVersion P W K.1 (dyadicScale (k : ℝ≥0)).1 1 (Y k)
  rw [hs]
  exact hY.band k

/-- **I03's input `S06AnnularPointExponentInput` (Proposition 6.2, SV-06.16), proved from the
bridged Proposition 6.2.** -/
theorem s06_annularPointExponentInput (p : Parameters)
    (hreal : S02SharpCoordinateRealizationInput p) (hatt : S04S05SharpAttachmentInput p)
    (hsrc : S05SharpLemma54Input p) : S06AnnularPointExponentInput p := by
  intro K Ω _ P W Y hY γ hγ hpos
  have hd := p.dimension
  have hξ := p.ξ.2
  set ξ := p.ξ.1 with hξdef
  have hW := hY.whiteNoise
  set H := s06SharpOf hY with hH
  have hsharp := s06_isSharpVersion_of_dyadic hY
  set Qp := (1 + γ) / ξ with hQp
  have hb : ∀ n, s06_sharpReference P ξ H (1 / 2) n = LQGMetric.lowerQuantile
      (P.map fun ω => HigherDimLFPP.lfppDistance p.d ξ (fun z => Y n z ω)) 2⁻¹ := by
    intro n
    have : ENNReal.ofReal (1 / 2 : ℝ) = 2⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    simp only [s06_sharpReference, this]
    rfl
  -- the upper point rate (4.3) from the given limit
  have hlim : Tendsto (fun n : ℕ => Real.log (s06_sharpReference P ξ H (1 / 2) n) /
      ((n : ℝ) * Real.log 2)) atTop (𝓝 γ) := by
    refine hγ.congr fun n => ?_
    rw [hb, div_div, mul_comm]
  have hχ : -(1 - ξ * Qp) = γ := by
    rw [hQp]; field_simp; ring
  have hupper : UpperPointRateInput (s06_sharpReference P ξ H (1 / 2)) (1 - ξ * Qp) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).exists_norm_le
      exact ⟨C, fun n => by simpa only [Real.norm_eq_abs] using hC _ ⟨n, rfl⟩⟩
    · rw [hχ]; exact hlim.limsup_eq
  -- `Qa ≤ Qp` (§4)
  have horder : S04ExponentOrderInput (annularQ K ξ) Qp := by
    have h := annularQ_le_upperPointQ hd K hξ (q := 1 / 2) (by norm_num) (by norm_num) hY
    obtain ⟨γ', hγ'⟩ := sharp_point_quantile_tendsto hd K hξ
    obtain ⟨h1, h2⟩ := hγ' (q := 1 / 2) (by norm_num) (by norm_num) hY
    have heq : γ' = γ := tendsto_nhds_unique h2 hγ
    have hup : upperPointExponent P (sharpPointField Y (dyadicRealization_continuous hY)) ξ
        (1 / 2) = γ := by
      rw [upperPointExponent, h1.limsup_eq, heq]
    unfold S04ExponentOrderInput
    rw [hup] at h
    exact h
  obtain ⟨qk, hrealY⟩ := hreal K hY
  obtain ⟨A, hA, hmomA, S, hchain, htube⟩ := hatt K hY γ hγ
  exact s06_proposition62_bridged hd P hW K H hsharp qk hrealY hξ hpos (by norm_num)
    (by norm_num) horder hupper ⟨A, hA, hmomA, S, hchain, htube⟩ (hsrc K hY)

/-- **Corollary 6.3 / (6.6) for the actual sharp field (bridged, SV-06.19).** For every dyadic
realization of the sharp field, with `Q = (1+γ)/ξ` where `γ` is the limit of the normalized log
reference medians (proved to exist by §4's `sharp_point_quantile_tendsto`), every fixed separated
buffered point family and every `0 < p < 2Q/ξ`: given Lemma 4.5's upper bound (4.10)
(`S04PointMomentUpperInput`, owner PR-SV-04), the moment roots have the full exponent
`-(1-ξQ)`, with the uniform upper estimate. The Lemma 2.7 and point-limit inputs are
discharged. -/
theorem s06_corollary63_bridged {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ)
    {ι : Type*} (G : E22BufferedFamily d ι) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} {Y : ℕ → Space d → Ω → ℝ}
    (hY : IsDyadicRealization K.1 P W Y) {γ : ℝ}
    (hγ : Tendsto (fun n : ℕ => Real.log (LQGMetric.lowerQuantile
        (P.map fun ω => HigherDimLFPP.lfppDistance d ξ (fun z => Y n z ω)) 2⁻¹) /
          Real.log 2 / n) atTop (𝓝 γ))
    {p q : ℝ} (hp : 0 < p) (hpQ : p < 2 * ((1 + γ) / ξ) / ξ) (hq0 : 0 < q) (hq1 : q < 1)
    (hupper : S04PointMomentUpperInput P
      (fun n i ω => HigherDimLFPP.lfppDistOn ξ (fun z => Y n z ω) (G.domain i) (G.x i) (G.y i))
      p ξ ((1 + γ) / ξ)) :
    (∀ i : ι, Tendsto
      (fun n : ℕ => Real.log ((∫ ω, (HigherDimLFPP.lfppDistOn ξ (fun z => Y n z ω)
        (G.domain i) (G.x i) (G.y i)) ^ p ∂P) ^ (1 / p)) /
        (Real.log 2 * (n : ℝ))) atTop (𝓝 (-(1 - ξ * ((1 + γ) / ξ))))) ∧
    (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (i : ι),
      (∫ ω, (HigherDimLFPP.lfppDistOn ξ (fun z => Y n z ω) (G.domain i) (G.x i) (G.y i)) ^ p ∂P)
        ^ (1 / p) ≤ C * (2 : ℝ) ^ ((-(1 - ξ * ((1 + γ) / ξ)) + δ) * n)) := by
  have hW := hY.whiteNoise
  have hsharp := s06_isSharpVersion_of_dyadic hY
  have hb : ∀ n, s06_sharpReference P ξ (s06SharpOf hY) (1 / 2) n = LQGMetric.lowerQuantile
      (P.map fun ω => HigherDimLFPP.lfppDistance d ξ (fun z => Y n z ω)) 2⁻¹ := by
    intro n
    have : ENNReal.ofReal (1 / 2 : ℝ) = 2⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    simp only [s06_sharpReference, this]
    rfl
  have hχ : -(1 - ξ * ((1 + γ) / ξ)) = γ := by field_simp; ring
  have hbL : Tendsto (fun n : ℕ => Real.log (s06_sharpReference P ξ (s06SharpOf hY) (1 / 2) n) /
      (Real.log 2 * (n : ℝ))) atTop (𝓝 (-(1 - ξ * ((1 + γ) / ξ)))) := by
    rw [hχ]
    refine hγ.congr fun n => ?_
    rw [hb, div_div]
  exact s06_pointMoment_limits_sharp (by omega) G K hξ hp hpQ hq0 hq1 (by norm_num) (by norm_num)
    hW (s06SharpOf hY) hsharp hbL hupper

end PositiveQMetric

#print axioms PositiveQMetric.s06_annularPointExponentInput
#print axioms PositiveQMetric.s06_corollary63_bridged
