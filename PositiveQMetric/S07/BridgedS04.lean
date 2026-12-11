import PositiveQMetric.S07.BridgedCenter
import PositiveQMetric.S07.BridgedRawCoreSharp
import PositiveQMetric.S04.Similarity
import PositiveQMetric.S04.B2_Erasure

/-!
# §7 for the actual fields, with the §4 inputs discharged

§4 landed with no named inputs (ada0896e7; SV-04.6 by PR-SV-04-B2, 93858a475). This file
discharges §7's three §4 inputs for the actual fields and restates the bridged wrappers of
`BridgedConvolution.lean`, `BridgedSharp.lean` and `BridgedCenter.lean` without them:

* `S04WeightedErasureInput d` — `S04.B2.s04WeightedErasureInput_holds` (every `d`);
* `S04AnnularQuantileRateInput` for the sharp field `srcH Hs` — `s04AnnularQuantileRateInput_source`
  below, from Proposition 4.4 (`annulusQuantile_annularQ_limit`, center `0`, level
  `p0.toReal`): the rate is `χ = 1 - ξ·annularQ K ξ`, so the restated wrappers take
  `hQa : Q = annularQ K ξ` (the paper's `Q` is the annular exponent; Proposition 6.2 identifies
  it with the point exponent);
* `S04RawCoreConstructionInput` — `s07_s04RawCoreConstructionInput_source` (convolution) and
  `s07_s04RawCoreConstructionInput_sharp_source` (sharp), PR-SV-04-B3's proof of SV-04.14's random
  core, adopted in `BridgedRawCore*.lean` (built on §4's landed `random_good_depth`/chain bounds and
  a cube-uniform good-mesh threshold).

The sharp SV-07.8 wrapper also uses §3's sharp Proposition 3.3 (`sv03RawSuccessiveMeshInput_sharp`,
`S03/Sharp.lean`, 27a376cef). What remains named are the §6 inputs `S06ReferenceMomentInput` and
`S06PointMomentRateInput` (Corollary 6.3, SV-06.19).
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLFPP.DGZ (latPt obox cbox)
open scoped NNReal ENNReal

namespace PositiveQMetric

/-- **`S04AnnularQuantileRateInput` for the actual sharp field** (SV-04.9, Proposition 4.4),
with `χ = 1 - ξ·Q` for `Q = annularQ K ξ`: §4's `annulusQuantile_annularQ_limit` at center `0`,
radius `R` and level `p0.toReal`, multiplied by `log 2`. -/
theorem s04AnnularQuantileRateInput_source {d : ℕ} (hd : 3 ≤ d) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {ξ Q R : ℝ} (hξ : 0 < ξ) (hQa : Q = annularQ K ξ) (hR : 0 < R) {p0 : ℝ≥0∞} (hp0 : 0 < p0)
    (hp1 : p0 < 1) :
    S04AnnularQuantileRateInput P (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x)
      ξ R (1 - ξ * Q) p0 := by
  subst hQa
  have hp0t : p0 ≠ ⊤ := ne_top_of_lt hp1
  have hq0 : 0 < p0.toReal := ENNReal.toReal_pos hp0.ne' hp0t
  have hq1 : p0.toReal < 1 := by
    simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top hp1
  have h := annulusQuantile_annularQ_limit hd K hξ hR (0 : Space d) hq0 hq1
    (sharp_isDyadicRealization hW hH)
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have h2 := h.mul_const (Real.log 2)
  unfold S04AnnularQuantileRateInput
  rw [neg_mul] at h2 ⊢
  refine h2.congr fun n => ?_
  simp only [annulusQuantile, ENNReal.ofReal_toReal hp0t]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · field_simp

/-- **SV-07.5 (7.3), actual convolution field, §4 discharged**: `bridged_conv_envelope_ratio` with `S04WeightedErasureInput`, `S04AnnularQuantileRateInput` and (where used) `S04RawCoreConstructionInput` proved; `Q` is the annular exponent `annularQ K ξ` (Proposition 4.4). -/
theorem bridged_conv_envelope_ratio_s04
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ Q R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R)
    (hη : 0 < η) (hp : 0 < p) {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+(Rρ+1))/R⌉₊+1)^d)) (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hQa : Q = annularQ K ξ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Kr : ℝ, 1 ≤ Kr ∧ ∀ t k : ℕ,
      s07Envelope P (srcX ρ Fd) ξ p Q R η p0 t /
        s07Envelope P (srcX ρ Fd) ξ p Q R η p0 (t+k) ≤ Kr * pow2 ((1-ξ*Q+δ)*k) := by
  subst hQa
  exact bridged_conv_envelope_ratio hd hW K hF ρ hH hK hRK hRρ hρ S04.B2.s04WeightedErasureInput_holds hξ hR hη hp hp0 hp1 hθ1 hpSmall hθ (s04AnnularQuantileRateInput_source hd hW K hH hξ rfl (by linarith) hp0 hp1) hδ

/-- **SV-07.7 (7.4), actual convolution field, §4 discharged**: `bridged_conv_normalized_point_moment` with `S04WeightedErasureInput`, `S04AnnularQuantileRateInput` and (where used) `S04RawCoreConstructionInput` proved; `Q` is the annular exponent `annularQ K ξ` (Proposition 4.4). -/
theorem bridged_conv_normalized_point_moment_s04
    {ι : Type} {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ Q R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R)
    (hη : 0 < η) (hp : 0 < p) {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+(Rρ+1))/R⌉₊+1)^d)) (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hQa : Q = annularQ K ξ) (hQ : 0 < Q) (hp8 : p < 1/8) {δ0 : ℝ} (hδ0 : 0 < δ0)
    (hδ0' : δ0 < ξ*Q - 2*p*ξ^2)
    (hMoment : S06ReferenceMomentInput P (fun n x ω => srcX ρ Fd n ω x) ξ p Q)
    (Γ : E22BufferedFamily d ι) (u : ℝ) (hu : u = p ∨ u = 2*p ∨ u = 4*p) :
    ∃ M : ℝ, 0 < M ∧ ∀ (n : ℕ) (g : ι),
      Integrable (fun ω =>
        (HigherDimLFPP.lfppDistOn ξ (srcX ρ Fd n ω) (Γ.domain g) (Γ.x g) (Γ.y g) /
          s07Envelope P (srcX ρ Fd) ξ p Q R η p0 n)^u) P ∧
      (∫ ω, (HigherDimLFPP.lfppDistOn ξ (srcX ρ Fd n ω) (Γ.domain g) (Γ.x g) (Γ.y g) /
          s07Envelope P (srcX ρ Fd) ξ p Q R η p0 n)^u ∂P) ≤ M := by
  subst hQa
  exact bridged_conv_normalized_point_moment hd hW K hF ρ hH hK hRK hRρ hρ S04.B2.s04WeightedErasureInput_holds hξ hR hη hp hp0 hp1 hθ1 hpSmall hθ (s04AnnularQuantileRateInput_source hd hW K hH hξ rfl (by linarith) hp0 hp1) hQ hp8 hδ0 hδ0' (s07_s04RawCoreConstructionInput_source hd hW K hF ρ hH hK hRρ hρ hξ _) hMoment Γ u hu

/-- **SV-07.11 (7.5), actual convolution field, §4 discharged**: `bridged_conv_upper_comparison` with `S04WeightedErasureInput`, `S04AnnularQuantileRateInput` and (where used) `S04RawCoreConstructionInput` proved; `Q` is the annular exponent `annularQ K ξ` (Proposition 4.4). -/
theorem bridged_conv_upper_comparison_s04
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ Q R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R)
    (hη : 0 < η) (hp : 0 < p) {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+(Rρ+1))/R⌉₊+1)^d)) (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hQa : Q = annularQ K ξ) (hQ : 0 < Q) (hp8 : p < 1/8) (hpQ : 8 * p * ξ < Q) {δ0 : ℝ}
    (hδ0 : 0 < δ0) (hδ0' : δ0 < ξ*Q - 2*p*ξ^2)
    (hMoment : S06ReferenceMomentInput P (fun n x ω => srcX ρ Fd n ω x) ξ p Q)
    (hSharp : S06PointMomentRateInput P (srcH Hs (fun k => (hH k).continuous)) ξ p Q
      (obox (0 : Space d) (3/2)) 0 (HigherDimLFPP.e₁ d))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Kε : ℝ, 0 < Kε ∧ ∀ j m : ℕ,
      referencePointMoment P ξ p (fun n x ω => srcX ρ Fd n ω x) (j+m) ≤
        Kε * s07Envelope P (srcX ρ Fd) ξ p Q R η p0 j * pow2 (-((1 - ξ * Q) - ε) * m) := by
  subst hQa
  exact bridged_conv_upper_comparison hd hW K hF ρ hH hK hRK hRρ hρ S04.B2.s04WeightedErasureInput_holds hξ hR hη hp hp0 hp1 hθ1 hpSmall hθ (s04AnnularQuantileRateInput_source hd hW K hH hξ rfl (by linarith) hp0 hp1) hQ hp8 hpQ hδ0 hδ0' (s07_s04RawCoreConstructionInput_source hd hW K hF ρ hH hK hRρ hρ hξ _) hMoment hSharp hε

/-- **SV-07.13 (7.6), actual convolution field, §4 discharged**: `bridged_conv_simultaneous_records` with `S04WeightedErasureInput`, `S04AnnularQuantileRateInput` and (where used) `S04RawCoreConstructionInput` proved; `Q` is the annular exponent `annularQ K ξ` (Proposition 4.4). -/
theorem bridged_conv_simultaneous_records_s04
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ Q R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R)
    (hη : 0 < η) (hp : 0 < p) {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+(Rρ+1))/R⌉₊+1)^d)) (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hQa : Q = annularQ K ξ) (hQ : 0 < Q) (hp8 : p < 1/8) (hpQ : 8 * p * ξ < Q) {δ0 : ℝ}
    (hδ0 : 0 < δ0) (hδ0' : δ0 < ξ*Q - 2*p*ξ^2)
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
          s07Envelope P (srcX ρ Fd) ξ p Q R η p0 (ns i) ≤ 1 := by
  subst hQa
  exact bridged_conv_simultaneous_records hd hW K hF ρ hH hK hRK hRρ hρ S04.B2.s04WeightedErasureInput_holds hξ hR hη hp hp0 hp1 hθ1 hpSmall hθ (s04AnnularQuantileRateInput_source hd hW K hH hξ rfl (by linarith) hp0 hp1) hQ hp8 hpQ hδ0 hδ0' (s07_s04RawCoreConstructionInput_source hd hW K hF ρ hH hK hRρ hρ hξ _) hMoment hSharp hunbdd

/-- **SV-07.14–15 (7.7), with integrability, actual convolution field, §4 discharged**: `bridged_conv_deterministic_short_bridges` with `S04WeightedErasureInput`, `S04AnnularQuantileRateInput` and (where used) `S04RawCoreConstructionInput` proved; `Q` is the annular exponent `annularQ K ξ` (Proposition 4.4). -/
theorem bridged_conv_deterministic_short_bridges_s04
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ Q R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R)
    (hη : 0 < η) (hp : 0 < p) {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+(Rρ+1))/R⌉₊+1)^d)) (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hQa : Q = annularQ K ξ) (hQ : 0 < Q) (hp8 : p < 1/8) {δ0 : ℝ} (hδ0 : 0 < δ0)
    (hδ0' : δ0 < ξ*Q - 2*p*ξ^2)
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
  subst hQa
  exact bridged_conv_deterministic_short_bridges hd hW K hF ρ hH hK hRK hRρ hρ S04.B2.s04WeightedErasureInput_holds hξ hR hη hp hp0 hp1 hθ1 hpSmall hθ (s04AnnularQuantileRateInput_source hd hW K hH hξ rfl (by linarith) hp0 hp1) hQ hp8 hδ0 hδ0' (s07_s04RawCoreConstructionInput_source hd hW K hF ρ hH hK hRρ hρ hξ _) hMoment hcompact hinside

/-- **SV-07.8, raw chain, actual convolution field, §4 discharged**: `bridged_conv_raw_chain` with `S04WeightedErasureInput`, `S04AnnularQuantileRateInput` and (where used) `S04RawCoreConstructionInput` proved; `Q` is the annular exponent `annularQ K ξ` (Proposition 4.4). -/
theorem bridged_conv_raw_chain_s04
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ Q R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R)
    (hη : 0 < η) (hp : 0 < p) {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+(Rρ+1))/R⌉₊+1)^d)) (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hQa : Q = annularQ K ξ)
    (hMoment : S06ReferenceMomentInput P (fun n x ω => srcX ρ Fd n ω x) ξ p Q) (z₀ : Space d)
    (R₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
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
              (ξ * sSup ((srcX ρ Fd n ω) '' (tube A n {x} ∪ tube A n {y})))))) := by
  subst hQa
  exact bridged_conv_raw_chain hd hW K hF ρ hH hK hRK hRρ hρ S04.B2.s04WeightedErasureInput_holds hξ hR hη hp hp0 hp1 hθ1 hpSmall hθ (s04AnnularQuantileRateInput_source hd hW K hH hξ rfl (by linarith) hp0 hp1) hMoment z₀ R₀ hε

/-- **§10 form of SV-07.4 (`S07CrossingLargeGapInput`), actual convolution field, §4 discharged**: `bridged_conv_crossingLargeGapInput` with `S04WeightedErasureInput`, `S04AnnularQuantileRateInput` and (where used) `S04RawCoreConstructionInput` proved; `Q` is the annular exponent `annularQ K ξ` (Proposition 4.4). -/
theorem bridged_conv_crossingLargeGapInput_s04
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ Q R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R)
    (hη : 0 < η) (hp : 0 < p) {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+(Rρ+1))/R⌉₊+1)^d)) (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hQa : Q = annularQ K ξ) :
    S07CrossingLargeGapInput (s07CrossingQuantile P (srcX ρ Fd) ξ R p0) (1 - ξ * Q) := by
  subst hQa
  exact bridged_conv_crossingLargeGapInput hd hW K hF ρ hH hK hRK hRρ hρ S04.B2.s04WeightedErasureInput_holds hξ hR hη hp hp0 hp1 hθ1 hpSmall hθ (s04AnnularQuantileRateInput_source hd hW K hH hξ rfl (by linarith) hp0 hp1)

/-- **§10 form of SV-07.13 (`S07SimultaneousRecordsInput`), actual convolution field, §4 discharged**: `bridged_conv_simultaneousRecordsInput` with `S04WeightedErasureInput`, `S04AnnularQuantileRateInput` and (where used) `S04RawCoreConstructionInput` proved; `Q` is the annular exponent `annularQ K ξ` (Proposition 4.4). -/
theorem bridged_conv_simultaneousRecordsInput_s04
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ Q R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R)
    (hη : 0 < η) (hp : 0 < p) {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+(Rρ+1))/R⌉₊+1)^d)) (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hQa : Q = annularQ K ξ) (hQ : 0 < Q) (hp8 : p < 1/8) (hpQ : 8 * p * ξ < Q) {δ0 : ℝ}
    (hδ0 : 0 < δ0) (hδ0' : δ0 < ξ*Q - 2*p*ξ^2)
    (hMoment : S06ReferenceMomentInput P (fun n x ω => srcX ρ Fd n ω x) ξ p Q)
    (hSharp : S06PointMomentRateInput P (srcH Hs (fun k => (hH k).continuous)) ξ p Q
      (obox (0 : Space d) (3/2)) 0 (HigherDimLFPP.e₁ d)) :
    S07SimultaneousRecordsInput (referencePointMoment P ξ p (fun n x ω => srcX ρ Fd n ω x))
      (s07CrossingQuantile P (srcX ρ Fd) ξ R p0) (1 - ξ * Q - η) := by
  subst hQa
  exact bridged_conv_simultaneousRecordsInput hd hW K hF ρ hH hK hRK hRρ hρ S04.B2.s04WeightedErasureInput_holds hξ hR hη hp hp0 hp1 hθ1 hpSmall hθ (s04AnnularQuantileRateInput_source hd hW K hH hξ rfl (by linarith) hp0 hp1) hQ hp8 hpQ hδ0 hδ0' (s07_s04RawCoreConstructionInput_source hd hW K hF ρ hH hK hRρ hρ hξ _) hMoment hSharp

/-- **§10 form of SV-07.15 (`S07ShortBridgeInput`), actual convolution field, §4 discharged**: `bridged_conv_shortBridgeInput` with `S04WeightedErasureInput`, `S04AnnularQuantileRateInput` and (where used) `S04RawCoreConstructionInput` proved; `Q` is the annular exponent `annularQ K ξ` (Proposition 4.4). -/
theorem bridged_conv_shortBridgeInput_s04
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ Q R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R)
    (hη : 0 < η) (hp : 0 < p) {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+(Rρ+1))/R⌉₊+1)^d)) (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hQa : Q = annularQ K ξ) (hQ : 0 < Q) (hp8 : p < 1/8) {δ0 : ℝ} (hδ0 : 0 < δ0)
    (hδ0' : δ0 < ξ*Q - 2*p*ξ^2)
    (hMoment : S06ReferenceMomentInput P (fun n x ω => srcX ρ Fd n ω x) ξ p Q) :
    S07ShortBridgeInput P
      (fun n ω x y => HigherDimLFPP.lfppDistOn ξ (srcX ρ Fd n ω) (HigherDimLFPP.cube d) x y)
      (s07Envelope P (srcX ρ Fd) ξ p Q R η p0) (HigherDimLFPP.cube d) p := by
  subst hQa
  exact bridged_conv_shortBridgeInput hd hW K hF ρ hH hK hRK hRρ hρ S04.B2.s04WeightedErasureInput_holds hξ hR hη hp hp0 hp1 hθ1 hpSmall hθ (s04AnnularQuantileRateInput_source hd hW K hH hξ rfl (by linarith) hp0 hp1) hQ hp8 hδ0 hδ0' (s07_s04RawCoreConstructionInput_source hd hW K hF ρ hH hK hRρ hρ hξ _) hMoment

/-- **the second prover's `S0711UpperComparisonInput`, actual convolution field, §4 discharged**: `bridged_conv_s0711UpperComparisonInput` with `S04WeightedErasureInput`, `S04AnnularQuantileRateInput` and (where used) `S04RawCoreConstructionInput` proved; `Q` is the annular exponent `annularQ K ξ` (Proposition 4.4). -/
theorem bridged_conv_s0711UpperComparisonInput_s04
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ Q R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R)
    (hη : 0 < η) (hp : 0 < p) {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+(Rρ+1))/R⌉₊+1)^d)) (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hQa : Q = annularQ K ξ) (hQ : 0 < Q) (hp8 : p < 1/8) (hpQ : 8 * p * ξ < Q) {δ0 : ℝ}
    (hδ0 : 0 < δ0) (hδ0' : δ0 < ξ*Q - 2*p*ξ^2)
    (hMoment : S06ReferenceMomentInput P (fun n x ω => srcX ρ Fd n ω x) ξ p Q)
    (hSharp : S06PointMomentRateInput P (srcH Hs (fun k => (hH k).continuous)) ξ p Q
      (obox (0 : Space d) (3/2)) 0 (HigherDimLFPP.e₁ d)) :
    S0711UpperComparisonInput P (fun n x ω => srcX ρ Fd n ω x) ξ p Q R η p0 := by
  subst hQa
  exact bridged_conv_s0711UpperComparisonInput hd hW K hF ρ hH hK hRK hRρ hρ S04.B2.s04WeightedErasureInput_holds hξ hR hη hp hp0 hp1 hθ1 hpSmall hθ (s04AnnularQuantileRateInput_source hd hW K hH hξ rfl (by linarith) hp0 hp1) hQ hp8 hpQ hδ0 hδ0' (s07_s04RawCoreConstructionInput_source hd hW K hF ρ hH hK hRρ hρ hξ _) hMoment hSharp

/-- **SV-07.8 tame attachment, actual convolution field, §4 and §5 discharged**; only the §6 reference-moment input remains. -/
theorem bridged_conv_tame_attachment_s04
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ Q R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R)
    (hη : 0 < η) (hp : 0 < p) {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+(Rρ+1))/R⌉₊+1)^d)) (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hQa : Q = annularQ K ξ) {α : ℝ} (hα : 0 < α) (hαQ : α < Q)
    (hMoment : S06ReferenceMomentInput P (fun n x ω => srcX ρ Fd n ω x) ξ p Q) (z₀ : Space d)
    (R₀ : ℝ) (Kwork U : Set (Space d)) (hU : IsOpen U) {Rb ρb : ℝ} (hRb : 0 < Rb) (hρb : 0 < ρb)
    (hbuf : ∀ z ∈ Kwork, ∀ y, maxDistance y z ≤ ρb →
      y ∈ U ∩ cbox z₀ R₀ ∧ y ∈ cbox (0 : Space d) Rb)
    {ε1 : ℝ} (hε1 : 0 < ε1) :
    ∃ err : ℕ → ℝ≥0∞, Tendsto err atTop (𝓝 0) ∧
      ∀ m n : ℕ, m ≤ n → ∀ z ∈ Kwork, ∃ E : Set Ω, MeasurableSet E ∧ P Eᶜ ≤ err m ∧
        ∀ ω ∈ E, ∀ x : Space d, maxDistance x z ≤ 1 * rscale m →
        ∀ u : ℝ, 0 ≤ u →
          barrier α m n (fun k y => srcH Hs (fun k => (hH k).continuous) k ω y) z x ≤ u →
          weightedDistanceIn ξ (srcX ρ Fd n ω) U x z ≤ ENNReal.ofReal
            (s07Envelope P (srcX ρ Fd) ξ p Q R η p0 n *
              Real.exp (-(ξ*Q*Real.log 2 - ε1)*m + ξ*u)) := by
  subst hQa
  exact bridged_conv_tame_attachment_center hd hW K hF ρ hH hK hRK hRρ hρ S04.B2.s04WeightedErasureInput_holds hξ hR hη hp hp0 hp1 hθ1 hpSmall hθ (s04AnnularQuantileRateInput_source hd hW K hH hξ rfl (by linarith) hp0 hp1) hα hαQ hMoment z₀ R₀ Kwork U hU hRb hρb hbuf hε1

/-- **SV-07.7 (7.4), actual sharp field, §4 discharged**: `bridged_sharp_normalized_point_moment` with the three §4 inputs proved; `Q = annularQ K ξ`. -/
theorem bridged_sharp_normalized_point_moment_s04
    {ι : Type} {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) {ξ Q R p η δ0 : ℝ} (hξ : 0 < ξ)
    (hQ : 0 < Q) (hR : 1 ≤ R) (hη : 0 < η) (hp : 0 < p) (hp8 : p < 1/8) (hpQ : 8 * p * ξ < Q)
    (hδ0 : 0 < δ0) (hδ0' : δ0 < ξ*Q - 2*p*ξ^2) {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1)
    (hθ1 : θ ≤ 1) (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5+RK)⌉₊+1)^d)) (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hQa : Q = annularQ K ξ)
    (hMoment : S06ReferenceMomentInput P
      (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) ξ p Q)
    (Γ : E22BufferedFamily d ι) (u : ℝ) (hu : u = p ∨ u = 2*p ∨ u = 4*p) :
    ∃ M : ℝ, 0 < M ∧ ∀ (n : ℕ) (g : ι),
      Integrable (fun ω =>
        (HigherDimLFPP.lfppDistOn ξ (srcH Hs (fun k => (hH k).continuous) n ω) (Γ.domain g)
          (Γ.x g) (Γ.y g) /
          s07Envelope P (srcH Hs (fun k => (hH k).continuous)) ξ p Q R η p0 n)^u) P ∧
      (∫ ω, (HigherDimLFPP.lfppDistOn ξ (srcH Hs (fun k => (hH k).continuous) n ω) (Γ.domain g)
          (Γ.x g) (Γ.y g) /
          s07Envelope P (srcH Hs (fun k => (hH k).continuous)) ξ p Q R η p0 n)^u ∂P) ≤ M := by
  subst hQa
  exact bridged_sharp_normalized_point_moment hd hW K hF ρ hH hK hRK S04.B2.s04WeightedErasureInput_holds hξ hQ hR hη hp hp8 hpQ hδ0 hδ0' hp0 hp1 hθ1 hpSmall hθ (s04AnnularQuantileRateInput_source hd hW K hH hξ rfl (by linarith) hp0 hp1) (s07_s04RawCoreConstructionInput_sharp_source hd hW K hH hK hξ _) hMoment Γ u hu

/-- **SV-07.11 (7.5), actual sharp field, §4 discharged**: `bridged_sharp_upper_comparison` with the three §4 inputs proved; `Q = annularQ K ξ`. -/
theorem bridged_sharp_upper_comparison_s04
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) {ξ Q R p η δ0 : ℝ} (hξ : 0 < ξ)
    (hQ : 0 < Q) (hR : 1 ≤ R) (hη : 0 < η) (hp : 0 < p) (hp8 : p < 1/8) (hpQ : 8 * p * ξ < Q)
    (hδ0 : 0 < δ0) (hδ0' : δ0 < ξ*Q - 2*p*ξ^2) {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1)
    (hθ1 : θ ≤ 1) (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5+RK)⌉₊+1)^d)) (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hQa : Q = annularQ K ξ)
    (hMoment : S06ReferenceMomentInput P
      (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) ξ p Q)
    (hSharp : S06PointMomentRateInput P (srcH Hs (fun k => (hH k).continuous)) ξ p Q
      (obox (0 : Space d) (3/2)) 0 (HigherDimLFPP.e₁ d))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Kε : ℝ, 0 < Kε ∧ ∀ j m : ℕ,
      referencePointMoment P ξ p (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x)
          (j+m) ≤
        Kε * s07Envelope P (srcH Hs (fun k => (hH k).continuous)) ξ p Q R η p0 j *
          pow2 (-((1 - ξ * Q) - ε) * m) := by
  subst hQa
  exact bridged_sharp_upper_comparison hd hW K hF ρ hH hK hRK S04.B2.s04WeightedErasureInput_holds hξ hQ hR hη hp hp8 hpQ hδ0 hδ0' hp0 hp1 hθ1 hpSmall hθ (s04AnnularQuantileRateInput_source hd hW K hH hξ rfl (by linarith) hp0 hp1) (s07_s04RawCoreConstructionInput_sharp_source hd hW K hH hK hξ _) hMoment hSharp hε

/-- **SV-07.13 (7.6), actual sharp field, §4 discharged**: `bridged_sharp_simultaneous_records` with the three §4 inputs proved; `Q = annularQ K ξ`. -/
theorem bridged_sharp_simultaneous_records_s04
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) {ξ Q R p η δ0 : ℝ} (hξ : 0 < ξ)
    (hQ : 0 < Q) (hR : 1 ≤ R) (hη : 0 < η) (hp : 0 < p) (hp8 : p < 1/8) (hpQ : 8 * p * ξ < Q)
    (hδ0 : 0 < δ0) (hδ0' : δ0 < ξ*Q - 2*p*ξ^2) {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1)
    (hθ1 : θ ≤ 1) (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5+RK)⌉₊+1)^d)) (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hQa : Q = annularQ K ξ)
    (hMoment : S06ReferenceMomentInput P
      (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) ξ p Q)
    (hSharp : S06PointMomentRateInput P (srcH Hs (fun k => (hH k).continuous)) ξ p Q
      (obox (0 : Space d) (3/2)) 0 (HigherDimLFPP.e₁ d))
    (hunbdd : ¬ BddAbove (range (recordRatio
      (referencePointMoment P ξ p (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x))
      (crossingEnvelope (s07CrossingQuantile P (srcH Hs (fun k => (hH k).continuous)) ξ R p0)
        (1 - ξ*Q - η))))) :
    ∃ cstar : ℝ, 0 < cstar ∧ ∃ ns : ℕ → ℕ, StrictMono ns ∧
      Tendsto (fun i => recordRatio
        (referencePointMoment P ξ p (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x))
        (crossingEnvelope (s07CrossingQuantile P (srcH Hs (fun k => (hH k).continuous)) ξ R p0)
          (1 - ξ*Q - η)) (ns i)) atTop atTop ∧
      ∀ i, crossingEnvelope (s07CrossingQuantile P (srcH Hs (fun k => (hH k).continuous)) ξ R p0)
          (1 - ξ*Q - η) (ns i) =
          s07CrossingQuantile P (srcH Hs (fun k => (hH k).continuous)) ξ R p0 (ns i) ∧
        cstar ≤ referencePointMoment P ξ p
          (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) (ns i) /
          s07Envelope P (srcH Hs (fun k => (hH k).continuous)) ξ p Q R η p0 (ns i) ∧
        referencePointMoment P ξ p (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x)
          (ns i) / s07Envelope P (srcH Hs (fun k => (hH k).continuous)) ξ p Q R η p0 (ns i) ≤ 1 := by
  subst hQa
  exact bridged_sharp_simultaneous_records hd hW K hF ρ hH hK hRK S04.B2.s04WeightedErasureInput_holds hξ hQ hR hη hp hp8 hpQ hδ0 hδ0' hp0 hp1 hθ1 hpSmall hθ (s04AnnularQuantileRateInput_source hd hW K hH hξ rfl (by linarith) hp0 hp1) (s07_s04RawCoreConstructionInput_sharp_source hd hW K hH hK hξ _) hMoment hSharp hunbdd

/-- **SV-07.14–15, actual sharp field, §4 discharged**: `bridged_sharp_deterministic_short_bridges` with the three §4 inputs proved; `Q = annularQ K ξ`. -/
theorem bridged_sharp_deterministic_short_bridges_s04
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) {ξ Q R p η δ0 : ℝ} (hξ : 0 < ξ)
    (hQ : 0 < Q) (hR : 1 ≤ R) (hη : 0 < η) (hp : 0 < p) (hp8 : p < 1/8) (hpQ : 8 * p * ξ < Q)
    (hδ0 : 0 < δ0) (hδ0' : δ0 < ξ*Q - 2*p*ξ^2) {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1)
    (hθ1 : θ ≤ 1) (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5+RK)⌉₊+1)^d)) (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hQa : Q = annularQ K ξ)
    (hMoment : S06ReferenceMomentInput P
      (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) ξ p Q)
    {V0 : Set (Space d)} (hcompact : IsCompact V0) (hinside : V0 ⊆ HigherDimLFPP.cube d) :
    (∃ k0 : ℕ, ∃ Cb : ℝ, 0 < Cb ∧ ∀ n k : ℕ, k ≤ n → k0 ≤ k →
      ∀ x ∈ V0, ∀ y ∈ V0,
      pow2 (-(k:ℝ)) ≤ dist x y → dist x y < pow2 (-(k:ℝ)+1) →
      (∫ ω, (HigherDimLFPP.lfppDistOn ξ (srcH Hs (fun k => (hH k).continuous) n ω)
        (HigherDimLFPP.cube d) x y /
        s07Envelope P (srcH Hs (fun k => (hH k).continuous)) ξ p Q R η p0 n)^p ∂P) ≤
          Cb * pow2 (-(p*(ξ*Q-δ0)-p^2*ξ^2/2)*k)) ∧
    (∃ β M : ℝ, 0 < β ∧ 0 < M ∧
      ∀ n : ℕ, ∀ x ∈ V0, ∀ y ∈ V0,
        (∫ ω, (HigherDimLFPP.lfppDistOn ξ (srcH Hs (fun k => (hH k).continuous) n ω)
          (HigherDimLFPP.cube d) x y /
          s07Envelope P (srcH Hs (fun k => (hH k).continuous)) ξ p Q R η p0 n)^p ∂P) ≤
            M * (dist x y)^β) := by
  subst hQa
  exact bridged_sharp_deterministic_short_bridges hd hW K hF ρ hH hK hRK S04.B2.s04WeightedErasureInput_holds hξ hQ hR hη hp hp8 hpQ hδ0 hδ0' hp0 hp1 hθ1 hpSmall hθ (s04AnnularQuantileRateInput_source hd hW K hH hξ rfl (by linarith) hp0 hp1) (s07_s04RawCoreConstructionInput_sharp_source hd hW K hH hK hξ _) hMoment hcompact hinside

/-- **SV-07.8 tame attachment, actual sharp field, §3, §4 and §5 discharged**: Proposition 3.3 for the sharp field from §3 (`sv03RawSuccessiveMeshInput_sharp`, working set `Wk ⊆ cbox zW RW`, `C₀ ≤ 1`); only the §6 reference-moment input remains. -/
theorem bridged_sharp_tame_attachment_s04
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) {ξ Q R p η α : ℝ} (hξ : 0 < ξ) (hR : 1 ≤ R)
    (hη : 0 < η) (hp : 0 < p) (hα : 0 < α) (hαQ : α < Q) {p0 θ : ℝ≥0∞} (hp0 : 0 < p0)
    (hp1 : p0 < 1) (hθ1 : θ ≤ 1) (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5+RK)⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹) (hQa : Q = annularQ K ξ)
    (hMoment : S06ReferenceMomentInput P
      (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) ξ p Q)
    (Wk : Set (Space d)) (C₀ : ℝ) (zW : Space d) (RW : ℝ) (hWk : Wk ⊆ cbox zW RW) (hC₀ : C₀ ≤ 1)
    (Kwork U : Set (Space d)) (hU : IsOpen U) {Rb ρb : ℝ} (hRb : 0 < Rb) (hρb : 0 < ρb)
    (hbuf : ∀ z ∈ Kwork, ∀ y, maxDistance y z ≤ ρb →
      y ∈ U ∩ Wk ∧ y ∈ cbox (0 : Space d) Rb)
    {ε1 : ℝ} (hε1 : 0 < ε1) :
    ∃ err : ℕ → ℝ≥0∞, Tendsto err atTop (𝓝 0) ∧
      ∀ m n : ℕ, m ≤ n → ∀ z ∈ Kwork, ∃ E : Set Ω, MeasurableSet E ∧ P Eᶜ ≤ err m ∧
        ∀ ω ∈ E, ∀ x : Space d, maxDistance x z ≤ C₀ * rscale m →
        ∀ u : ℝ, 0 ≤ u →
          barrier α m n (fun k y => srcH Hs (fun k => (hH k).continuous) k ω y) z x ≤ u →
          weightedDistanceIn ξ (srcH Hs (fun k => (hH k).continuous) n ω) U x z ≤ ENNReal.ofReal
            (s07Envelope P (srcH Hs (fun k => (hH k).continuous)) ξ p Q R η p0 n *
              Real.exp (-(ξ*Q*Real.log 2 - ε1)*m + ξ*u)) := by
  subst hQa
  exact bridged_sharp_tame_attachment_center hd hW K hH hK S04.B2.s04WeightedErasureInput_holds hξ hR hη hp hα hαQ hp0 hp1 hθ1 hpSmall hθ (s04AnnularQuantileRateInput_source hd hW K hH hξ rfl (by linarith) hp0 hp1) hMoment Wk C₀ (sv03RawSuccessiveMeshInput_sharp hd hW K hH hK hWk hξ hC₀) Kwork U hU hRb hρb hbuf hε1

end PositiveQMetric

#print axioms PositiveQMetric.s04AnnularQuantileRateInput_source
#print axioms PositiveQMetric.bridged_conv_envelope_ratio_s04
#print axioms PositiveQMetric.bridged_conv_normalized_point_moment_s04
#print axioms PositiveQMetric.bridged_conv_upper_comparison_s04
#print axioms PositiveQMetric.bridged_conv_simultaneous_records_s04
#print axioms PositiveQMetric.bridged_conv_deterministic_short_bridges_s04
#print axioms PositiveQMetric.bridged_conv_raw_chain_s04
#print axioms PositiveQMetric.bridged_conv_crossingLargeGapInput_s04
#print axioms PositiveQMetric.bridged_conv_simultaneousRecordsInput_s04
#print axioms PositiveQMetric.bridged_conv_shortBridgeInput_s04
#print axioms PositiveQMetric.bridged_conv_s0711UpperComparisonInput_s04
#print axioms PositiveQMetric.bridged_conv_tame_attachment_s04
#print axioms PositiveQMetric.bridged_sharp_normalized_point_moment_s04
#print axioms PositiveQMetric.bridged_sharp_upper_comparison_s04
#print axioms PositiveQMetric.bridged_sharp_simultaneous_records_s04
#print axioms PositiveQMetric.bridged_sharp_deterministic_short_bridges_s04
#print axioms PositiveQMetric.bridged_sharp_tame_attachment_s04
