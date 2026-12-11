import PositiveQMetric.S07.BridgedS06

/-!
# §7 (blueprint SV-07): the main results for the actual fields, with no named input

SV-07.5–SV-07.15 and the three §10 forms, for both fields of the paper:

* the **stationary convolution field** `X_n = srcX ρ Fd n` (§2's `X_t = H_{0,∞} * ρ_{2^{-t}}`,
  F-0's `sourceStationary`), with coarse field `H_n = srcH Hs n`, fine field from F-0's `Fd`;
* the **sharp field** `H_n = srcH Hs n` (F-0's continuous sharp versions).

Every named input of `S07/Inputs.lean` used by these statements is proved:

| input | proof |
|---|---|
| §2 (E-21, F-0) and §3 (Proposition 3.3, both fields) | `BridgedInputs`, `BridgedSharp`, `S03/Sharp` |
| §4 (`S04WeightedErasureInput`, `S04AnnularQuantileRateInput`, `S04RawCoreConstructionInput`) | `BridgedS04`, `BridgedRawCore*` |
| §5 (`S05CenterBarrierInput`) | `BridgedCenter` |
| §6 (`S06ReferenceMomentInput`, `S06PointMomentRateInput`) | `BridgedS06` (§6's Corollary 6.3; Hölder transfer to the convolution field) |

The exponent `Q` is not a free parameter here: it is the paper's `Q = annularQ K ξ` (Proposition
4.4's annular exponent, equal to the point exponent `(1+γ)/ξ` by Proposition 6.2,
`s07_annularQ_eq_pointQ`). The hypothesis `hQa : Q = annularQ K ξ` of `BridgedS04.lean` is
therefore discharged by `rfl`. What remains in the statements are the defining properties of the
data (white noise, fine and sharp versions, supports of `K` and `ρ`), the standing assumption
`0 < Q` of the paper (`hQ : 0 < annularQ K ξ`), and the parameter ranges of the source
(`p`, `δ₀`, `p₀`, `θ`, ...). Where a §6 input enters, `0 < p < 2Q/ξ` is derived from the stated
ranges (`s07_pQ_of_eight`, `s07_pQ_of_delta`). Only the raw chain and the convolution tame
attachment, which have no other `p`-range, state it as `hpQ2`.

The statements are generated from the originals in `BridgedS04.lean` by
`planning/drafts/PR-SV-07/gen_final.py`, which keeps the binders and conclusions verbatim with
`Q := annularQ K ξ`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLFPP.DGZ (latPt obox cbox)
open scoped NNReal ENNReal

namespace PositiveQMetric

/-- A fixed mollifier (radial, nonnegative, unit mass): the library's `bumpTest 0 0`. It is
auxiliary only: §6's statements are phrased through `Assembly.Parameters`, which carry a
mollifier, and the sharp tame-attachment statement has none of its own. -/
def s07Mollifier (d : ℕ) : Mollifier d :=
  ⟨HigherDimLQGMetric.bumpTest 0 0, fun x => HigherDimLQGMetric.bumpTest_nonneg 0 0 x,
    fun x y hxy => by
      rw [HigherDimLQGMetric.bumpTest_apply, HigherDimLQGMetric.bumpTest_apply]
      congr 1
      apply HigherDimLQGMetric.radialProfile_eq_of_norm_eq
      rw [sub_zero, sub_zero, norm_smul, norm_smul, hxy],
    HigherDimLQGMetric.integral_bumpTest 0 0⟩

/-- `8pξ < Q` gives the source range `p < 2Q/ξ`. -/
theorem s07_pQ_of_eight {ξ p Q : ℝ} (hξ : 0 < ξ) (hp : 0 < p) (hpQ : 8 * p * ξ < Q) :
    p < 2 * Q / ξ := by
  rw [lt_div_iff₀ hξ]
  nlinarith [mul_pos hp hξ]

/-- `0 < δ₀ < ξQ - 2pξ²` gives the source range `p < 2Q/ξ`. -/
theorem s07_pQ_of_delta {ξ p Q δ0 : ℝ} (hξ : 0 < ξ) (hp : 0 < p) (hδ0 : 0 < δ0)
    (hδ0' : δ0 < ξ * Q - 2 * p * ξ ^ 2) : p < 2 * Q / ξ := by
  rw [lt_div_iff₀ hξ]
  nlinarith [mul_pos hp hξ, mul_pos (mul_pos hp hξ) hξ]

/-- **`S04AnnularQuantileRateInput` for the actual stationary convolution field** (Proposition
4.4 for `X = srcX ρ Fd`, §4's `stationaryAnnulusQuantile_annularQ_limit_source`), with
`χ = 1 - ξ·annularQ K ξ`. -/
theorem s04AnnularQuantileRateInput_conv {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {ξ R : ℝ} (hξ : 0 < ξ) (hR : 0 < R) {p0 : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) :
    S04AnnularQuantileRateInput P (fun n x ω => srcX ρ Fd n ω x) ξ R
      (1 - ξ * annularQ K ξ) p0 := by
  have hp0t : p0 ≠ ⊤ := ne_top_of_lt hp1
  have hq0 : 0 < p0.toReal := ENNReal.toReal_pos hp0.ne' hp0t
  have hq1 : p0.toReal < 1 := by
    simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top hp1
  have h := stationaryAnnulusQuantile_annularQ_limit_source hd K hξ ρ hR (0 : Space d) hq0 hq1
    (sharp_isDyadicRealization hW hH) hF
  have h2 := h.mul_const (Real.log 2)
  unfold S04AnnularQuantileRateInput
  rw [neg_mul] at h2 ⊢
  refine h2.congr fun n => ?_
  simp only [stationaryAnnulusQuantile, ENNReal.ofReal_toReal hp0t]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · field_simp
    rfl

/-- **SV-07.6, actual stationary convolution field, with no named input**: the reference
moment `A`, the crossing envelope `C` and the combined envelope `B` have logarithmic rate
`-χ log 2`, `χ = 1 - ξQ`, `Q = annularQ K ξ`, and the record ratio is subexponential. -/
theorem s07_final_conv_log_rates {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {ξ R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R) (hη : 0 < η) (hp : 0 < p)
    (hQ : 0 < annularQ K ξ) (hpQ : p < 2 * annularQ K ξ / ξ)
    {p0 : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) :
    let χ := 1 - ξ * annularQ K ξ
    let A := referencePointMoment P ξ p (fun n x ω => srcX ρ Fd n ω x)
    let c := fun n => LQGMetric.lowerQuantile
      (P.map (fun ω => HigherDimLQGMetric.DGZ.acrossDist ξ (fun z => srcX ρ Fd n ω z)
        0 (2*R) R)) p0
    let C := crossingEnvelope c (χ - η)
    let B := combinedEnvelope A C
    Tendsto (fun n : ℕ => Real.log (A n) / n) atTop (𝓝 (-χ * Real.log 2)) ∧
    Tendsto (fun n : ℕ => Real.log (C n) / n) atTop (𝓝 (-χ * Real.log 2)) ∧
    Tendsto (fun n : ℕ => Real.log (B n) / n) atTop (𝓝 (-χ * Real.log 2)) ∧
    Tendsto (fun n : ℕ => Real.log (recordRatio A C n) / n) atTop (𝓝 0) :=
  reference_envelopes_log_rates hd (X := fun n x ω => srcX ρ Fd n ω x)
    (fun n ω => (srcX ρ Fd n ω).continuous) (fun n x => measX (ρ := ρ) hF n x) hR hη hp0 hp1
    (s07_referenceMomentInput_conv hd hW K hF ρ hH hξ hQ hp hpQ)
    (s04AnnularQuantileRateInput_conv hd hW K hF ρ hH hξ hR hp0 hp1)

/-- **SV-07.6, actual sharp field, with no named input.** -/
theorem s07_final_sharp_log_rates {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {ξ R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R) (hη : 0 < η) (hp : 0 < p)
    (hQ : 0 < annularQ K ξ) (hpQ : p < 2 * annularQ K ξ / ξ)
    {p0 : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) :
    let χ := 1 - ξ * annularQ K ξ
    let A := referencePointMoment P ξ p
      (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x)
    let c := fun n => LQGMetric.lowerQuantile
      (P.map (fun ω => HigherDimLQGMetric.DGZ.acrossDist ξ
        (fun z => srcH Hs (fun k => (hH k).continuous) n ω z) 0 (2*R) R)) p0
    let C := crossingEnvelope c (χ - η)
    let B := combinedEnvelope A C
    Tendsto (fun n : ℕ => Real.log (A n) / n) atTop (𝓝 (-χ * Real.log 2)) ∧
    Tendsto (fun n : ℕ => Real.log (C n) / n) atTop (𝓝 (-χ * Real.log 2)) ∧
    Tendsto (fun n : ℕ => Real.log (B n) / n) atTop (𝓝 (-χ * Real.log 2)) ∧
    Tendsto (fun n : ℕ => Real.log (recordRatio A C n) / n) atTop (𝓝 0) :=
  reference_envelopes_log_rates hd
    (X := fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x)
    (fun n ω => (srcH Hs (fun k => (hH k).continuous) n ω).continuous)
    (fun n x => (hH n).measurable x) hR hη hp0 hp1
    (s07_referenceMomentInput_sharp hd hW K hH (s07Mollifier d) hξ hQ hp hpQ)
    (s04AnnularQuantileRateInput_source hd hW K hH hξ rfl hR hp0 hp1)

/-- **SV-07.12, actual stationary convolution field, with no named input**: bounded gaps of the
reference moment, `A_{j+m} ≤ H_M A_j` for `m ≤ M` (`p ≤ 1`). -/
theorem s07_final_conv_bounded_gap {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {Rρ : ℝ} (hRρ : 0 ≤ Rρ) (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    {ξ p : ℝ} (hξ : 0 < ξ) (hp : 0 < p) (hp1 : p ≤ 1) (hQ : 0 < annularQ K ξ)
    (hpQ : p < 2 * annularQ K ξ / ξ) (M : ℕ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ j m : ℕ, m ≤ M →
      referencePointMoment P ξ p (fun n x ω => srcX ρ Fd n ω x) (j+m) ≤
        H * referencePointMoment P ξ p (fun n x ω => srcX ρ Fd n ω x) j :=
  pointMoment_bounded_gap hξ hp hp1 (fun n x ω => srcX ρ Fd n ω x)
    (fun n ω => (srcX ρ Fd n ω).continuous) _ _
    (s02ExactIndependentSplitInput_source hW K hF ρ hH)
    (s02BoundedCoarseSupInput_source hW K hF ρ hH hRρ hρ)
    (s07_referenceMomentInput_conv hd hW K hF ρ hH hξ hQ hp hpQ) M

/-- **SV-07.12, actual sharp field, with no named input.** -/
theorem s07_final_sharp_bounded_gap {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {ξ p : ℝ} (hξ : 0 < ξ) (hp : 0 < p) (hp1 : p ≤ 1) (hQ : 0 < annularQ K ξ)
    (hpQ : p < 2 * annularQ K ξ / ξ) (M : ℕ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ j m : ℕ, m ≤ M →
      referencePointMoment P ξ p (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x)
          (j+m) ≤
        H * referencePointMoment P ξ p
          (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) j :=
  pointMoment_bounded_gap hξ hp hp1 (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x)
    (fun n ω => (srcH Hs (fun k => (hH k).continuous) n ω).continuous) _ _
    (s02ExactIndependentSplitInput_sharp hW K hH)
    (s02BoundedCoarseSupInput_sharp hW K hF ρ hH)
    (s07_referenceMomentInput_sharp hd hW K hH ρ hξ hQ hp hpQ) M

/-- **The hypothesis `0 < annularQ K ξ` is the paper's standing assumption `Q > 0`**: for the
actual sharp field, with `γ` the point exponent, `0 < Q_a ↔ 0 < Q_p = (1+γ)/ξ` (`Q_a ≤ Q_p`
always, §4's `annularQ_le_upperPointQ`; `Q_p > 0 ⇒ Q_a = Q_p`, Proposition 6.2). -/
theorem s07_annularQ_pos_iff {d : ℕ} (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {ξ : ℝ}
    (hξ : 0 < ξ) :
    ∃ γ : ℝ, Tendsto (fun n : ℕ => Real.log (LQGMetric.lowerQuantile
        (P.map fun ω => HigherDimLFPP.lfppDistance d ξ
          (fun z => srcH Hs (fun k => (hH k).continuous) n ω z)) 2⁻¹) / Real.log 2 / n)
        atTop (𝓝 γ) ∧ (0 < annularQ K ξ ↔ 0 < (1 + γ) / ξ) := by
  have hY := sharp_isDyadicRealization hW hH
  obtain ⟨γ, hγall⟩ := sharp_point_quantile_tendsto hd K hξ
  obtain ⟨hb, hlam⟩ := hγall (q := 1 / 2) (by norm_num) (by norm_num) hY
  have hle := annularQ_le_upperPointQ hd K hξ (q := 1 / 2) (by norm_num) (by norm_num) hY
  have hup : upperPointExponent P (sharpPointField _ (dyadicRealization_continuous hY)) ξ
      (1 / 2) = γ := hb.limsup_eq
  rw [hup] at hle
  refine ⟨γ, hlam, fun hQ => lt_of_lt_of_le hQ hle, fun hpos => ?_⟩
  let Hr : ℝ → Space d → Ω → ℝ := fun t => Hs t.toNNReal
  have hHr : ∀ t : ℝ, 0 ≤ t → HigherDimLFPP.IsBandVersion P W K.1 ((2 : ℝ) ^ (-t)) 1 (Hr t) := by
    intro t ht
    have h := hH t.toNNReal
    simp only [IsSharpVersion, dyadicScale, Real.coe_toNNReal t ht] at h
    exact h
  have h62 : annularQ K ξ = (1 + γ) / ξ := (s06_proposition62_full_of_raw
    (s07Params hd hξ (s07Mollifier d)) (Interfaces.i03_s03SharpRawMeshInput hd) K hY Hr hHr hlam
    hpos).1
  rw [h62]
  exact hpos

/-- **SV-07.5 (7.3), envelope ratios, actual stationary convolution field `srcX ρ Fd` (coarse field `srcH Hs`), with no named input.** `Q` is the paper's exponent `annularQ K ξ` (Propositions 4.4 and 6.2); the hypotheses are the defining properties of the data and the parameter ranges of the source. -/
theorem s07_final_conv_envelope_ratio
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R)
    (hη : 0 < η) (hp : 0 < p) {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+(Rρ+1))/R⌉₊+1)^d)) (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ Kr : ℝ, 1 ≤ Kr ∧ ∀ t k : ℕ,
      s07Envelope P (srcX ρ Fd) ξ p (annularQ K ξ) R η p0 t /
        s07Envelope P (srcX ρ Fd) ξ p (annularQ K ξ) R η p0 (t+k) ≤ Kr * pow2 ((1-ξ*(annularQ K ξ)+δ)*k) := by
  exact bridged_conv_envelope_ratio_s04 (Q := annularQ K ξ) hd hW K hF ρ hH hK hRK hRρ hρ hξ hR hη hp hp0 hp1 hθ1 hpSmall hθ rfl hδ

/-- **§10 form of SV-07.4 (7.2), `S07CrossingLargeGapInput`, actual stationary convolution field `srcX ρ Fd` (coarse field `srcH Hs`), with no named input.** `Q` is the paper's exponent `annularQ K ξ` (Propositions 4.4 and 6.2); the hypotheses are the defining properties of the data and the parameter ranges of the source. -/
theorem s07_final_conv_crossingLargeGapInput
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R)
    (hη : 0 < η) (hp : 0 < p) {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+(Rρ+1))/R⌉₊+1)^d)) (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹) :
    S07CrossingLargeGapInput (s07CrossingQuantile P (srcX ρ Fd) ξ R p0) (1 - ξ * (annularQ K ξ)) := by
  exact bridged_conv_crossingLargeGapInput_s04 (Q := annularQ K ξ) hd hW K hF ρ hH hK hRK hRρ hρ hξ hR hη hp hp0 hp1 hθ1 hpSmall hθ rfl

/-- **SV-07.7 (7.4), uniform normalized point moments, actual stationary convolution field `srcX ρ Fd` (coarse field `srcH Hs`), with no named input.** `Q` is the paper's exponent `annularQ K ξ` (Propositions 4.4 and 6.2); the hypotheses are the defining properties of the data and the parameter ranges of the source. -/
theorem s07_final_conv_normalized_point_moment
    {ι : Type} {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R)
    (hη : 0 < η) (hp : 0 < p) {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+(Rρ+1))/R⌉₊+1)^d)) (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hQ : 0 < (annularQ K ξ)) (hp8 : p < 1/8) {δ0 : ℝ} (hδ0 : 0 < δ0)
    (hδ0' : δ0 < ξ*(annularQ K ξ) - 2*p*ξ^2) (Γ : E22BufferedFamily d ι) (u : ℝ)
    (hu : u = p ∨ u = 2*p ∨ u = 4*p) :
    ∃ M : ℝ, 0 < M ∧ ∀ (n : ℕ) (g : ι),
      Integrable (fun ω =>
        (HigherDimLFPP.lfppDistOn ξ (srcX ρ Fd n ω) (Γ.domain g) (Γ.x g) (Γ.y g) /
          s07Envelope P (srcX ρ Fd) ξ p (annularQ K ξ) R η p0 n)^u) P ∧
      (∫ ω, (HigherDimLFPP.lfppDistOn ξ (srcX ρ Fd n ω) (Γ.domain g) (Γ.x g) (Γ.y g) /
          s07Envelope P (srcX ρ Fd) ξ p (annularQ K ξ) R η p0 n)^u ∂P) ≤ M := by
  have hpQ2 : p < 2 * annularQ K ξ / ξ := s07_pQ_of_delta hξ hp hδ0 hδ0'
  exact bridged_conv_normalized_point_moment_s04 (Q := annularQ K ξ) hd hW K hF ρ hH hK hRK hRρ hρ hξ hR hη hp hp0 hp1 hθ1 hpSmall hθ rfl hQ hp8 hδ0 hδ0' (s07_referenceMomentInput_conv hd hW K hF ρ hH hξ hQ hp hpQ2) Γ u hu

/-- **SV-07.8, raw chain in `B` units, actual stationary convolution field `srcX ρ Fd` (coarse field `srcH Hs`), with no named input.** `Q` is the paper's exponent `annularQ K ξ` (Propositions 4.4 and 6.2); the hypotheses are the defining properties of the data and the parameter ranges of the source. -/
theorem s07_final_conv_raw_chain
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R)
    (hη : 0 < η) (hp : 0 < p) {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+(Rρ+1))/R⌉₊+1)^d)) (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hQ : 0 < annularQ K ξ) (hpQ2 : p < 2 * annularQ K ξ / ξ) (z₀ : Space d) (R₀ : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C > 0, ∃ A > 0, ∃ E : ℕ → ℕ → Set Ω,
      (∀ m n, MeasurableSet (E m n)) ∧
      Tendsto (fun m : ℕ => ⨆ n : {n : ℕ // m ≤ n}, P (E m n)ᶜ) atTop (𝓝 0) ∧
      (∀ m n, m ≤ n → ∀ ω ∈ E m n,
        ∀ x ∈ cbox z₀ R₀, ∀ y ∈ cbox z₀ R₀, ∀ U : Set (Space d), IsOpen U →
        maxDistance x y ≤ 1 * rscale m →
        (∀ k ∈ Finset.Icc m n, (tube A k {x} ∪ tube A k {y}) ⊆ U ∩ cbox z₀ R₀) →
        weightedDistanceIn ξ (srcX ρ Fd n ω) U x y /
          ENNReal.ofReal (s07Envelope P (srcX ρ Fd) ξ p (annularQ K ξ) R η p0 n) ≤ ENNReal.ofReal
          (C * (∑ k ∈ Finset.Ico m n,
            (2 : ℝ) ^ (-(ξ * (annularQ K ξ) - ε) * k) * Real.exp
              (ξ * sSup ((srcH Hs (fun k => (hH k).continuous) k ω) ''
                (tube A k {x} ∪ tube A k {y}))) +
            (2 : ℝ) ^ (-(ξ * (annularQ K ξ) - ε) * n) * Real.exp
              (ξ * sSup ((srcX ρ Fd n ω) '' (tube A n {x} ∪ tube A n {y})))))) := by
  exact bridged_conv_raw_chain_s04 (Q := annularQ K ξ) hd hW K hF ρ hH hK hRK hRρ hρ hξ hR hη hp hp0 hp1 hθ1 hpSmall hθ rfl (s07_referenceMomentInput_conv hd hW K hF ρ hH hξ hQ hp hpQ2) z₀ R₀ hε

/-- **SV-07.8, tame attachment (Lemma 5.5 with `B` and `Q`), actual stationary convolution field `srcX ρ Fd` (coarse field `srcH Hs`), with no named input.** `Q` is the paper's exponent `annularQ K ξ` (Propositions 4.4 and 6.2); the hypotheses are the defining properties of the data and the parameter ranges of the source. -/
theorem s07_final_conv_tame_attachment
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R)
    (hη : 0 < η) (hp : 0 < p) {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+(Rρ+1))/R⌉₊+1)^d)) (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hpQ2 : p < 2 * annularQ K ξ / ξ) {α : ℝ} (hα : 0 < α) (hαQ : α < (annularQ K ξ))
    (z₀ : Space d) (R₀ : ℝ) (Kwork U : Set (Space d)) (hU : IsOpen U) {Rb ρb : ℝ} (hRb : 0 < Rb)
    (hρb : 0 < ρb)
    (hbuf : ∀ z ∈ Kwork, ∀ y, maxDistance y z ≤ ρb →
      y ∈ U ∩ cbox z₀ R₀ ∧ y ∈ cbox (0 : Space d) Rb)
    {ε1 : ℝ} (hε1 : 0 < ε1) :
    ∃ err : ℕ → ℝ≥0∞, Tendsto err atTop (𝓝 0) ∧
      ∀ m n : ℕ, m ≤ n → ∀ z ∈ Kwork, ∃ E : Set Ω, MeasurableSet E ∧ P Eᶜ ≤ err m ∧
        ∀ ω ∈ E, ∀ x : Space d, maxDistance x z ≤ 1 * rscale m →
        ∀ u : ℝ, 0 ≤ u →
          barrier α m n (fun k y => srcH Hs (fun k => (hH k).continuous) k ω y) z x ≤ u →
          weightedDistanceIn ξ (srcX ρ Fd n ω) U x z ≤ ENNReal.ofReal
            (s07Envelope P (srcX ρ Fd) ξ p (annularQ K ξ) R η p0 n *
              Real.exp (-(ξ*(annularQ K ξ)*Real.log 2 - ε1)*m + ξ*u)) := by
  have hQ : 0 < annularQ K ξ := hα.trans hαQ
  exact bridged_conv_tame_attachment_s04 (Q := annularQ K ξ) hd hW K hF ρ hH hK hRK hRρ hρ hξ hR hη hp hp0 hp1 hθ1 hpSmall hθ rfl hα hαQ (s07_referenceMomentInput_conv hd hW K hF ρ hH hξ hQ hp hpQ2) z₀ R₀ Kwork U hU hRb hρb hbuf hε1

/-- **SV-07.11, Lemma 7.3 / (7.5), actual stationary convolution field `srcX ρ Fd` (coarse field `srcH Hs`), with no named input.** `Q` is the paper's exponent `annularQ K ξ` (Propositions 4.4 and 6.2); the hypotheses are the defining properties of the data and the parameter ranges of the source. -/
theorem s07_final_conv_upper_comparison
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R)
    (hη : 0 < η) (hp : 0 < p) {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+(Rρ+1))/R⌉₊+1)^d)) (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hQ : 0 < (annularQ K ξ)) (hp8 : p < 1/8) (hpQ : 8 * p * ξ < (annularQ K ξ)) {δ0 : ℝ}
    (hδ0 : 0 < δ0) (hδ0' : δ0 < ξ*(annularQ K ξ) - 2*p*ξ^2) {ε : ℝ} (hε : 0 < ε) :
    ∃ Kε : ℝ, 0 < Kε ∧ ∀ j m : ℕ,
      referencePointMoment P ξ p (fun n x ω => srcX ρ Fd n ω x) (j+m) ≤
        Kε * s07Envelope P (srcX ρ Fd) ξ p (annularQ K ξ) R η p0 j * pow2 (-((1 - ξ * (annularQ K ξ)) - ε) * m) := by
  have hpQ2 : p < 2 * annularQ K ξ / ξ := s07_pQ_of_eight hξ hp hpQ
  exact bridged_conv_upper_comparison_s04 (Q := annularQ K ξ) hd hW K hF ρ hH hK hRK hRρ hρ hξ hR hη hp hp0 hp1 hθ1 hpSmall hθ rfl hQ hp8 hpQ hδ0 hδ0' (s07_referenceMomentInput_conv hd hW K hF ρ hH hξ hQ hp hpQ2) (s07_pointMomentRateInput_sharp_small hd hW K hH ρ hξ hQ hp hpQ2) hε

/-- **SV-07.11 in the form `S0711UpperComparisonInput`, actual stationary convolution field `srcX ρ Fd` (coarse field `srcH Hs`), with no named input.** `Q` is the paper's exponent `annularQ K ξ` (Propositions 4.4 and 6.2); the hypotheses are the defining properties of the data and the parameter ranges of the source. -/
theorem s07_final_conv_s0711UpperComparisonInput
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R)
    (hη : 0 < η) (hp : 0 < p) {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+(Rρ+1))/R⌉₊+1)^d)) (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hQ : 0 < (annularQ K ξ)) (hp8 : p < 1/8) (hpQ : 8 * p * ξ < (annularQ K ξ)) {δ0 : ℝ}
    (hδ0 : 0 < δ0) (hδ0' : δ0 < ξ*(annularQ K ξ) - 2*p*ξ^2) :
    S0711UpperComparisonInput P (fun n x ω => srcX ρ Fd n ω x) ξ p (annularQ K ξ) R η p0 := by
  have hpQ2 : p < 2 * annularQ K ξ / ξ := s07_pQ_of_eight hξ hp hpQ
  exact bridged_conv_s0711UpperComparisonInput_s04 (Q := annularQ K ξ) hd hW K hF ρ hH hK hRK hRρ hρ hξ hR hη hp hp0 hp1 hθ1 hpSmall hθ rfl hQ hp8 hpQ hδ0 hδ0' (s07_referenceMomentInput_conv hd hW K hF ρ hH hξ hQ hp hpQ2) (s07_pointMomentRateInput_sharp_small hd hW K hH ρ hξ hQ hp hpQ2)

/-- **SV-07.13, Proposition 7.4 / (7.6), actual stationary convolution field `srcX ρ Fd` (coarse field `srcH Hs`), with no named input.** `Q` is the paper's exponent `annularQ K ξ` (Propositions 4.4 and 6.2); the hypotheses are the defining properties of the data and the parameter ranges of the source. -/
theorem s07_final_conv_simultaneous_records
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R)
    (hη : 0 < η) (hp : 0 < p) {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+(Rρ+1))/R⌉₊+1)^d)) (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hQ : 0 < (annularQ K ξ)) (hp8 : p < 1/8) (hpQ : 8 * p * ξ < (annularQ K ξ)) {δ0 : ℝ}
    (hδ0 : 0 < δ0) (hδ0' : δ0 < ξ*(annularQ K ξ) - 2*p*ξ^2)
    (hunbdd : ¬ BddAbove (range (recordRatio
      (referencePointMoment P ξ p (fun n x ω => srcX ρ Fd n ω x))
      (crossingEnvelope (s07CrossingQuantile P (srcX ρ Fd) ξ R p0) (1 - ξ*(annularQ K ξ) - η))))) :
    ∃ cstar : ℝ, 0 < cstar ∧ ∃ ns : ℕ → ℕ, StrictMono ns ∧
      Tendsto (fun i => recordRatio (referencePointMoment P ξ p (fun n x ω => srcX ρ Fd n ω x))
        (crossingEnvelope (s07CrossingQuantile P (srcX ρ Fd) ξ R p0) (1 - ξ*(annularQ K ξ) - η))
          (ns i)) atTop atTop ∧
      ∀ i, crossingEnvelope (s07CrossingQuantile P (srcX ρ Fd) ξ R p0) (1 - ξ*(annularQ K ξ) - η)
          (ns i) = s07CrossingQuantile P (srcX ρ Fd) ξ R p0 (ns i) ∧
        cstar ≤ referencePointMoment P ξ p (fun n x ω => srcX ρ Fd n ω x) (ns i) /
          s07Envelope P (srcX ρ Fd) ξ p (annularQ K ξ) R η p0 (ns i) ∧
        referencePointMoment P ξ p (fun n x ω => srcX ρ Fd n ω x) (ns i) /
          s07Envelope P (srcX ρ Fd) ξ p (annularQ K ξ) R η p0 (ns i) ≤ 1 := by
  have hpQ2 : p < 2 * annularQ K ξ / ξ := s07_pQ_of_eight hξ hp hpQ
  exact bridged_conv_simultaneous_records_s04 (Q := annularQ K ξ) hd hW K hF ρ hH hK hRK hRρ hρ hξ hR hη hp hp0 hp1 hθ1 hpSmall hθ rfl hQ hp8 hpQ hδ0 hδ0' (s07_referenceMomentInput_conv hd hW K hF ρ hH hξ hQ hp hpQ2) (s07_pointMomentRateInput_sharp_small hd hW K hH ρ hξ hQ hp hpQ2) hunbdd

/-- **§10 form of SV-07.13, `S07SimultaneousRecordsInput`, actual stationary convolution field `srcX ρ Fd` (coarse field `srcH Hs`), with no named input.** `Q` is the paper's exponent `annularQ K ξ` (Propositions 4.4 and 6.2); the hypotheses are the defining properties of the data and the parameter ranges of the source. -/
theorem s07_final_conv_simultaneousRecordsInput
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R)
    (hη : 0 < η) (hp : 0 < p) {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+(Rρ+1))/R⌉₊+1)^d)) (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hQ : 0 < (annularQ K ξ)) (hp8 : p < 1/8) (hpQ : 8 * p * ξ < (annularQ K ξ)) {δ0 : ℝ}
    (hδ0 : 0 < δ0) (hδ0' : δ0 < ξ*(annularQ K ξ) - 2*p*ξ^2) :
    S07SimultaneousRecordsInput (referencePointMoment P ξ p (fun n x ω => srcX ρ Fd n ω x))
      (s07CrossingQuantile P (srcX ρ Fd) ξ R p0) (1 - ξ * (annularQ K ξ) - η) := by
  have hpQ2 : p < 2 * annularQ K ξ / ξ := s07_pQ_of_eight hξ hp hpQ
  exact bridged_conv_simultaneousRecordsInput_s04 (Q := annularQ K ξ) hd hW K hF ρ hH hK hRK hRρ hρ hξ hR hη hp hp0 hp1 hθ1 hpSmall hθ rfl hQ hp8 hpQ hδ0 hδ0' (s07_referenceMomentInput_conv hd hW K hF ρ hH hξ hQ hp hpQ2) (s07_pointMomentRateInput_sharp_small hd hW K hH ρ hξ hQ hp hpQ2)

/-- **SV-07.14–15, Lemma 7.5 / (7.7) with integrability, actual stationary convolution field `srcX ρ Fd` (coarse field `srcH Hs`), with no named input.** `Q` is the paper's exponent `annularQ K ξ` (Propositions 4.4 and 6.2); the hypotheses are the defining properties of the data and the parameter ranges of the source. -/
theorem s07_final_conv_deterministic_short_bridges
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R)
    (hη : 0 < η) (hp : 0 < p) {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+(Rρ+1))/R⌉₊+1)^d)) (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hQ : 0 < (annularQ K ξ)) (hp8 : p < 1/8) {δ0 : ℝ} (hδ0 : 0 < δ0)
    (hδ0' : δ0 < ξ*(annularQ K ξ) - 2*p*ξ^2) {V0 : Set (Space d)} (hcompact : IsCompact V0)
    (hinside : V0 ⊆ HigherDimLFPP.cube d) :
    (∃ k0 : ℕ, ∃ Cb : ℝ, 0 < Cb ∧ ∀ n k : ℕ, k ≤ n → k0 ≤ k →
      ∀ x ∈ V0, ∀ y ∈ V0,
      pow2 (-(k:ℝ)) ≤ dist x y → dist x y < pow2 (-(k:ℝ)+1) →
      (∫ ω, (HigherDimLFPP.lfppDistOn ξ (srcX ρ Fd n ω) (HigherDimLFPP.cube d) x y /
        s07Envelope P (srcX ρ Fd) ξ p (annularQ K ξ) R η p0 n)^p ∂P) ≤
          Cb * pow2 (-(p*(ξ*(annularQ K ξ)-δ0)-p^2*ξ^2/2)*k)) ∧
    (∃ M β : ℝ, 0 ≤ M ∧ 0 < β ∧
      ∀ n : ℕ, ∀ x ∈ V0, ∀ y ∈ V0,
        Integrable (fun ω => (HigherDimLFPP.lfppDistOn ξ (srcX ρ Fd n ω)
          (HigherDimLFPP.cube d) x y / s07Envelope P (srcX ρ Fd) ξ p (annularQ K ξ) R η p0 n)^p) P ∧
        (∫ ω, (HigherDimLFPP.lfppDistOn ξ (srcX ρ Fd n ω) (HigherDimLFPP.cube d) x y /
          s07Envelope P (srcX ρ Fd) ξ p (annularQ K ξ) R η p0 n)^p ∂P) ≤ M * ‖x - y‖^β) := by
  have hpQ2 : p < 2 * annularQ K ξ / ξ := s07_pQ_of_delta hξ hp hδ0 hδ0'
  exact bridged_conv_deterministic_short_bridges_s04 (Q := annularQ K ξ) hd hW K hF ρ hH hK hRK hRρ hρ hξ hR hη hp hp0 hp1 hθ1 hpSmall hθ rfl hQ hp8 hδ0 hδ0' (s07_referenceMomentInput_conv hd hW K hF ρ hH hξ hQ hp hpQ2) hcompact hinside

/-- **§10 form of SV-07.15, `S07ShortBridgeInput`, actual stationary convolution field `srcX ρ Fd` (coarse field `srcH Hs`), with no named input.** `Q` is the paper's exponent `annularQ K ξ` (Propositions 4.4 and 6.2); the hypotheses are the defining properties of the data and the parameter ranges of the source. -/
theorem s07_final_conv_shortBridgeInput
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R)
    (hη : 0 < η) (hp : 0 < p) {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+(Rρ+1))/R⌉₊+1)^d)) (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hQ : 0 < (annularQ K ξ)) (hp8 : p < 1/8) {δ0 : ℝ} (hδ0 : 0 < δ0)
    (hδ0' : δ0 < ξ*(annularQ K ξ) - 2*p*ξ^2) :
    S07ShortBridgeInput P
      (fun n ω x y => HigherDimLFPP.lfppDistOn ξ (srcX ρ Fd n ω) (HigherDimLFPP.cube d) x y)
      (s07Envelope P (srcX ρ Fd) ξ p (annularQ K ξ) R η p0) (HigherDimLFPP.cube d) p := by
  have hpQ2 : p < 2 * annularQ K ξ / ξ := s07_pQ_of_delta hξ hp hδ0 hδ0'
  exact bridged_conv_shortBridgeInput_s04 (Q := annularQ K ξ) hd hW K hF ρ hH hK hRK hRρ hρ hξ hR hη hp hp0 hp1 hθ1 hpSmall hθ rfl hQ hp8 hδ0 hδ0' (s07_referenceMomentInput_conv hd hW K hF ρ hH hξ hQ hp hpQ2)

/-- **SV-07.7 (7.4), actual sharp field `srcH Hs`, with no named input.** `Q` is the paper's exponent `annularQ K ξ` (Propositions 4.4 and 6.2); the hypotheses are the defining properties of the data and the parameter ranges of the source. -/
theorem s07_final_sharp_normalized_point_moment
    {ι : Type} {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) {ξ R p η δ0 : ℝ} (hξ : 0 < ξ)
    (hQ : 0 < (annularQ K ξ)) (hR : 1 ≤ R) (hη : 0 < η) (hp : 0 < p) (hp8 : p < 1/8)
    (hpQ : 8 * p * ξ < (annularQ K ξ)) (hδ0 : 0 < δ0) (hδ0' : δ0 < ξ*(annularQ K ξ) - 2*p*ξ^2)
    {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5+RK)⌉₊+1)^d)) (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (Γ : E22BufferedFamily d ι) (u : ℝ) (hu : u = p ∨ u = 2*p ∨ u = 4*p) :
    ∃ M : ℝ, 0 < M ∧ ∀ (n : ℕ) (g : ι),
      Integrable (fun ω =>
        (HigherDimLFPP.lfppDistOn ξ (srcH Hs (fun k => (hH k).continuous) n ω) (Γ.domain g)
          (Γ.x g) (Γ.y g) /
          s07Envelope P (srcH Hs (fun k => (hH k).continuous)) ξ p (annularQ K ξ) R η p0 n)^u) P ∧
      (∫ ω, (HigherDimLFPP.lfppDistOn ξ (srcH Hs (fun k => (hH k).continuous) n ω) (Γ.domain g)
          (Γ.x g) (Γ.y g) /
          s07Envelope P (srcH Hs (fun k => (hH k).continuous)) ξ p (annularQ K ξ) R η p0 n)^u ∂P) ≤ M := by
  have hpQ2 : p < 2 * annularQ K ξ / ξ := s07_pQ_of_eight hξ hp hpQ
  exact bridged_sharp_normalized_point_moment_s04 (Q := annularQ K ξ) hd hW K hF ρ hH hK hRK hξ hQ hR hη hp hp8 hpQ hδ0 hδ0' hp0 hp1 hθ1 hpSmall hθ rfl (s07_referenceMomentInput_sharp hd hW K hH ρ hξ hQ hp hpQ2) Γ u hu

/-- **SV-07.8, tame attachment, actual sharp field `srcH Hs`, with no named input.** `Q` is the paper's exponent `annularQ K ξ` (Propositions 4.4 and 6.2); the hypotheses are the defining properties of the data and the parameter ranges of the source. -/
theorem s07_final_sharp_tame_attachment
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) {ξ R p η α : ℝ} (hξ : 0 < ξ) (hR : 1 ≤ R)
    (hη : 0 < η) (hp : 0 < p) (hα : 0 < α) (hαQ : α < (annularQ K ξ)) {p0 θ : ℝ≥0∞}
    (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1) (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5+RK)⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹) (hpQ2 : p < 2 * annularQ K ξ / ξ) (Wk : Set (Space d)) (C₀ : ℝ)
    (zW : Space d) (RW : ℝ) (hWk : Wk ⊆ cbox zW RW) (hC₀ : C₀ ≤ 1) (Kwork U : Set (Space d))
    (hU : IsOpen U) {Rb ρb : ℝ} (hRb : 0 < Rb) (hρb : 0 < ρb)
    (hbuf : ∀ z ∈ Kwork, ∀ y, maxDistance y z ≤ ρb →
      y ∈ U ∩ Wk ∧ y ∈ cbox (0 : Space d) Rb)
    {ε1 : ℝ} (hε1 : 0 < ε1) :
    ∃ err : ℕ → ℝ≥0∞, Tendsto err atTop (𝓝 0) ∧
      ∀ m n : ℕ, m ≤ n → ∀ z ∈ Kwork, ∃ E : Set Ω, MeasurableSet E ∧ P Eᶜ ≤ err m ∧
        ∀ ω ∈ E, ∀ x : Space d, maxDistance x z ≤ C₀ * rscale m →
        ∀ u : ℝ, 0 ≤ u →
          barrier α m n (fun k y => srcH Hs (fun k => (hH k).continuous) k ω y) z x ≤ u →
          weightedDistanceIn ξ (srcH Hs (fun k => (hH k).continuous) n ω) U x z ≤ ENNReal.ofReal
            (s07Envelope P (srcH Hs (fun k => (hH k).continuous)) ξ p (annularQ K ξ) R η p0 n *
              Real.exp (-(ξ*(annularQ K ξ)*Real.log 2 - ε1)*m + ξ*u)) := by
  have hQ : 0 < annularQ K ξ := hα.trans hαQ
  exact bridged_sharp_tame_attachment_s04 (Q := annularQ K ξ) hd hW K hH hK hξ hR hη hp hα hαQ hp0 hp1 hθ1 hpSmall hθ rfl (s07_referenceMomentInput_sharp hd hW K hH (s07Mollifier d) hξ hQ hp hpQ2) Wk C₀ zW RW hWk hC₀ Kwork U hU hRb hρb hbuf hε1

/-- **SV-07.11 (7.5), actual sharp field `srcH Hs`, with no named input.** `Q` is the paper's exponent `annularQ K ξ` (Propositions 4.4 and 6.2); the hypotheses are the defining properties of the data and the parameter ranges of the source. -/
theorem s07_final_sharp_upper_comparison
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) {ξ R p η δ0 : ℝ} (hξ : 0 < ξ)
    (hQ : 0 < (annularQ K ξ)) (hR : 1 ≤ R) (hη : 0 < η) (hp : 0 < p) (hp8 : p < 1/8)
    (hpQ : 8 * p * ξ < (annularQ K ξ)) (hδ0 : 0 < δ0) (hδ0' : δ0 < ξ*(annularQ K ξ) - 2*p*ξ^2)
    {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5+RK)⌉₊+1)^d)) (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∃ Kε : ℝ, 0 < Kε ∧ ∀ j m : ℕ,
      referencePointMoment P ξ p (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x)
          (j+m) ≤
        Kε * s07Envelope P (srcH Hs (fun k => (hH k).continuous)) ξ p (annularQ K ξ) R η p0 j *
          pow2 (-((1 - ξ * (annularQ K ξ)) - ε) * m) := by
  have hpQ2 : p < 2 * annularQ K ξ / ξ := s07_pQ_of_eight hξ hp hpQ
  exact bridged_sharp_upper_comparison_s04 (Q := annularQ K ξ) hd hW K hF ρ hH hK hRK hξ hQ hR hη hp hp8 hpQ hδ0 hδ0' hp0 hp1 hθ1 hpSmall hθ rfl (s07_referenceMomentInput_sharp hd hW K hH ρ hξ hQ hp hpQ2) (s07_pointMomentRateInput_sharp_small hd hW K hH ρ hξ hQ hp hpQ2) hε

/-- **SV-07.13 (7.6), actual sharp field `srcH Hs`, with no named input.** `Q` is the paper's exponent `annularQ K ξ` (Propositions 4.4 and 6.2); the hypotheses are the defining properties of the data and the parameter ranges of the source. -/
theorem s07_final_sharp_simultaneous_records
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) {ξ R p η δ0 : ℝ} (hξ : 0 < ξ)
    (hQ : 0 < (annularQ K ξ)) (hR : 1 ≤ R) (hη : 0 < η) (hp : 0 < p) (hp8 : p < 1/8)
    (hpQ : 8 * p * ξ < (annularQ K ξ)) (hδ0 : 0 < δ0) (hδ0' : δ0 < ξ*(annularQ K ξ) - 2*p*ξ^2)
    {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5+RK)⌉₊+1)^d)) (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hunbdd : ¬ BddAbove (range (recordRatio
      (referencePointMoment P ξ p (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x))
      (crossingEnvelope (s07CrossingQuantile P (srcH Hs (fun k => (hH k).continuous)) ξ R p0)
        (1 - ξ*(annularQ K ξ) - η))))) :
    ∃ cstar : ℝ, 0 < cstar ∧ ∃ ns : ℕ → ℕ, StrictMono ns ∧
      Tendsto (fun i => recordRatio
        (referencePointMoment P ξ p (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x))
        (crossingEnvelope (s07CrossingQuantile P (srcH Hs (fun k => (hH k).continuous)) ξ R p0)
          (1 - ξ*(annularQ K ξ) - η)) (ns i)) atTop atTop ∧
      ∀ i, crossingEnvelope (s07CrossingQuantile P (srcH Hs (fun k => (hH k).continuous)) ξ R p0)
          (1 - ξ*(annularQ K ξ) - η) (ns i) =
          s07CrossingQuantile P (srcH Hs (fun k => (hH k).continuous)) ξ R p0 (ns i) ∧
        cstar ≤ referencePointMoment P ξ p
          (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) (ns i) /
          s07Envelope P (srcH Hs (fun k => (hH k).continuous)) ξ p (annularQ K ξ) R η p0 (ns i) ∧
        referencePointMoment P ξ p (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x)
          (ns i) / s07Envelope P (srcH Hs (fun k => (hH k).continuous)) ξ p (annularQ K ξ) R η p0 (ns i) ≤ 1 := by
  have hpQ2 : p < 2 * annularQ K ξ / ξ := s07_pQ_of_eight hξ hp hpQ
  exact bridged_sharp_simultaneous_records_s04 (Q := annularQ K ξ) hd hW K hF ρ hH hK hRK hξ hQ hR hη hp hp8 hpQ hδ0 hδ0' hp0 hp1 hθ1 hpSmall hθ rfl (s07_referenceMomentInput_sharp hd hW K hH ρ hξ hQ hp hpQ2) (s07_pointMomentRateInput_sharp_small hd hW K hH ρ hξ hQ hp hpQ2) hunbdd

/-- **SV-07.14–15, actual sharp field `srcH Hs`, with no named input.** `Q` is the paper's exponent `annularQ K ξ` (Propositions 4.4 and 6.2); the hypotheses are the defining properties of the data and the parameter ranges of the source. -/
theorem s07_final_sharp_deterministic_short_bridges
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) {ξ R p η δ0 : ℝ} (hξ : 0 < ξ)
    (hQ : 0 < (annularQ K ξ)) (hR : 1 ≤ R) (hη : 0 < η) (hp : 0 < p) (hp8 : p < 1/8)
    (hpQ : 8 * p * ξ < (annularQ K ξ)) (hδ0 : 0 < δ0) (hδ0' : δ0 < ξ*(annularQ K ξ) - 2*p*ξ^2)
    {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5+RK)⌉₊+1)^d)) (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹) {V0 : Set (Space d)}
    (hcompact : IsCompact V0) (hinside : V0 ⊆ HigherDimLFPP.cube d) :
    (∃ k0 : ℕ, ∃ Cb : ℝ, 0 < Cb ∧ ∀ n k : ℕ, k ≤ n → k0 ≤ k →
      ∀ x ∈ V0, ∀ y ∈ V0,
      pow2 (-(k:ℝ)) ≤ dist x y → dist x y < pow2 (-(k:ℝ)+1) →
      (∫ ω, (HigherDimLFPP.lfppDistOn ξ (srcH Hs (fun k => (hH k).continuous) n ω)
        (HigherDimLFPP.cube d) x y /
        s07Envelope P (srcH Hs (fun k => (hH k).continuous)) ξ p (annularQ K ξ) R η p0 n)^p ∂P) ≤
          Cb * pow2 (-(p*(ξ*(annularQ K ξ)-δ0)-p^2*ξ^2/2)*k)) ∧
    (∃ β M : ℝ, 0 < β ∧ 0 < M ∧
      ∀ n : ℕ, ∀ x ∈ V0, ∀ y ∈ V0,
        (∫ ω, (HigherDimLFPP.lfppDistOn ξ (srcH Hs (fun k => (hH k).continuous) n ω)
          (HigherDimLFPP.cube d) x y /
          s07Envelope P (srcH Hs (fun k => (hH k).continuous)) ξ p (annularQ K ξ) R η p0 n)^p ∂P) ≤
            M * (dist x y)^β) := by
  have hpQ2 : p < 2 * annularQ K ξ / ξ := s07_pQ_of_eight hξ hp hpQ
  exact bridged_sharp_deterministic_short_bridges_s04 (Q := annularQ K ξ) hd hW K hF ρ hH hK hRK hξ hQ hR hη hp hp8 hpQ hδ0 hδ0' hp0 hp1 hθ1 hpSmall hθ rfl (s07_referenceMomentInput_sharp hd hW K hH ρ hξ hQ hp hpQ2) hcompact hinside

end PositiveQMetric

#print axioms PositiveQMetric.s07Mollifier
#print axioms PositiveQMetric.s07_pQ_of_eight
#print axioms PositiveQMetric.s07_pQ_of_delta
#print axioms PositiveQMetric.s04AnnularQuantileRateInput_conv
#print axioms PositiveQMetric.s07_final_conv_log_rates
#print axioms PositiveQMetric.s07_final_sharp_log_rates
#print axioms PositiveQMetric.s07_final_conv_bounded_gap
#print axioms PositiveQMetric.s07_final_sharp_bounded_gap
#print axioms PositiveQMetric.s07_annularQ_pos_iff
#print axioms PositiveQMetric.s07_final_conv_envelope_ratio
#print axioms PositiveQMetric.s07_final_conv_crossingLargeGapInput
#print axioms PositiveQMetric.s07_final_conv_normalized_point_moment
#print axioms PositiveQMetric.s07_final_conv_raw_chain
#print axioms PositiveQMetric.s07_final_conv_tame_attachment
#print axioms PositiveQMetric.s07_final_conv_upper_comparison
#print axioms PositiveQMetric.s07_final_conv_s0711UpperComparisonInput
#print axioms PositiveQMetric.s07_final_conv_simultaneous_records
#print axioms PositiveQMetric.s07_final_conv_simultaneousRecordsInput
#print axioms PositiveQMetric.s07_final_conv_deterministic_short_bridges
#print axioms PositiveQMetric.s07_final_conv_shortBridgeInput
#print axioms PositiveQMetric.s07_final_sharp_normalized_point_moment
#print axioms PositiveQMetric.s07_final_sharp_tame_attachment
#print axioms PositiveQMetric.s07_final_sharp_upper_comparison
#print axioms PositiveQMetric.s07_final_sharp_simultaneous_records
#print axioms PositiveQMetric.s07_final_sharp_deterministic_short_bridges
