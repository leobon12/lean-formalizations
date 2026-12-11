import PositiveQMetric.S10.BridgedTheorem111
import PositiveQMetric.S07.Final

/-!
# Theorem 11.1 items 1–3 and SV-10.12 for the actual field, with §7 final plugged in

Packet PR-SV-10 (round 2, bridged forms). §7 is proved with no named input
(`S07/Final.lean`, 9be5d6a6d); in particular the integer short bridges (7.7) for the actual
convolution field, `s07_final_conv_shortBridgeInput`, have no input left (§6's Corollary 6.3 is
discharged by §7's `BridgedS06.lean`). With it:

* `s10br_endpointMoments_final`: SV-10.12 / Theorem 11.1(3) (I06's
  `S10StationaryEndpointMoments`) from the normalizer comparisons of SV-10.7/10.8/10.10 alone;
* `s10br_theorem_11_1_final`: Theorem 11.1 items 1–3 from the normalizer comparisons and
  Lemma 5.2 for annuli about `0` alone;
* `s10br_real_depth_large_gap`: SV-10.9 (real-depth large gap) from §7's input-free large gap,
  Lemma 5.2 for two thin shells and `k c_n ≤ C_n`.

The exponent is the paper's `Q = annularQ K ξ` (`hQ : 0 < annularQ K ξ` is the paper's standing
assumption); the other hypotheses are the defining properties of the data (supports of `K` and
`ρ`) and the parameter ranges of §7 (`R, η, p_m, p₀, θ, δ₀`). The normalizer comparisons
(`b_n ≤ K C_n`, `B_n ≤ K₁ b_n` for §7's envelope, the integer ratios and the fractional bridge)
are SV-10.7/10.8/10.10 for the actual field (PR-SV-10-B2's `B2_Normalizers.lean`); Lemma 5.2 for
annuli about `0` is §5's input-free `crossing_inverse_tail_conv` (PR-SV-10-B2's
`s10b2_crossingTail_source`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set
open HigherDimLFPP
open HigherDimLQGMetric.DGZ
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces

/-- **SV-10.12 / Theorem 11.1(3) for the actual stationary field** (I06's
`S10StationaryEndpointMoments`, moment order `p_m/8`), from the normalizer comparisons alone
(§7's short bridges are input-free). -/
theorem s10br_endpointMoments_final (p : Parameters) [NeZero p.d] {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex p.d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel p.d) {Fd : Ω → Distribution p.d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport p.ρ.1 ⊆ Metric.closedBall 0 Rρ)
    {R η pm : ℝ} (hR : 0 < R) (hη : 0 < η) (hpm : 0 < pm) {p0 θ : ℝ≥0∞} (hp0 : 0 < p0)
    (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7 ^ p.d * p0 ≤ θ ^ ((⌈2 * (5 * R + RK + (Rρ + 1)) / R⌉₊ + 1) ^ p.d))
    (hθ : (3 : ℝ≥0∞) ^ p.d * θ ≤ 2⁻¹)
    (hQ : 0 < annularQ K p.ξ.1) (hp8 : pm < 1 / 8) {δ0 : ℝ} (hδ0 : 0 < δ0)
    (hδ0' : δ0 < p.ξ.1 * annularQ K p.ξ.1 - 2 * pm * p.ξ.1 ^ 2)
    (b : ℝ≥0 → ℝ) (hb : ∀ t, 0 < b t) {K₁ : ℝ} (hK₁ : 0 < K₁)
    (hBb : ∀ n : ℕ, s07Envelope P (srcX p.ρ Fd) p.ξ.1 pm (annularQ K p.ξ.1) R η p0 n ≤ K₁ * b n)
    (hint : S10StationaryIntegerRatios p b) (hfrac : S10StationaryFractionalBridge b) :
    S10StationaryEndpointMoments p P Fd b := by
  have hP := hW.isProbabilityMeasure
  choose Hs hHs using fun k : ℝ≥0 => exists_sharpVersion hW K k
  have hpQ2 : pm < 2 * annularQ K p.ξ.1 / p.ξ.1 := s07_pQ_of_delta p.ξ.2 hpm hδ0 hδ0'
  exact s10br_endpointMoments p hW K hF hK hRK hRρ hρ hR hη hpm hp0 hp1 hθ1 hpSmall hθ rfl hQ
    hp8 hδ0 hδ0'
    (s07_referenceMomentInput_conv p.dimension hW K hF p.ρ hHs p.ξ.2 hQ hpm hpQ2)
    b hb hK₁ hBb hint hfrac

/-- **Theorem 11.1, items 1–3, for the actual stationary convolution field**, from the
normalizer comparisons of SV-10.7/10.8/10.10 and Lemma 5.2 for annuli about `0` alone (every
§2, §3, §4, §6 and §7 input discharged). -/
theorem s10br_theorem_11_1_final (p : Parameters) [NeZero p.d] {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex p.d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel p.d) {Fd : Ω → Distribution p.d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (b : ℝ≥0 → ℝ) (hb : ∀ t, 0 < b t) (hint : S10StationaryIntegerRatios p b)
    (hfrac : S10StationaryFractionalBridge b) (Cn : ℕ → ℝ) (hCn : ∀ n, 0 < Cn n) {Kb : ℝ}
    (hKb : 0 < Kb) (hbC : ∀ n : ℕ, b n ≤ Kb * Cn n)
    (htail : ∀ ρo ρi : ℝ, 0 < ρi → ρi < ρo → S05InverseCrossingTailInput P
      (fun n ω => acrossDist p.ξ.1 (sourceStationary p.ρ Fd n ω) 0 ρo ρi) Cn)
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport p.ρ.1 ⊆ Metric.closedBall 0 Rρ)
    {R η pm : ℝ} (hR : 0 < R) (hη : 0 < η) (hpm : 0 < pm) {p0 θ : ℝ≥0∞} (hp0 : 0 < p0)
    (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7 ^ p.d * p0 ≤ θ ^ ((⌈2 * (5 * R + RK + (Rρ + 1)) / R⌉₊ + 1) ^ p.d))
    (hθ : (3 : ℝ≥0∞) ^ p.d * θ ≤ 2⁻¹)
    (hQ : 0 < annularQ K p.ξ.1) (hp8 : pm < 1 / 8) {δ0 : ℝ} (hδ0 : 0 < δ0)
    (hδ0' : δ0 < p.ξ.1 * annularQ K p.ξ.1 - 2 * pm * p.ξ.1 ^ 2)
    {K₁ : ℝ} (hK₁ : 0 < K₁)
    (hBb : ∀ n : ℕ, s07Envelope P (srcX p.ρ Fd) p.ξ.1 pm (annularQ K p.ξ.1) R η p0 n ≤
      K₁ * b n) :
    (∀ η' : ℝ, 0 < η' → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      c * pow2 ((χ p - η') * (t - s)) ≤ s10brR b s / s10brR b t ∧
        s10brR b s / s10brR b t ≤ C * pow2 ((χ p + η') * (t - s))) ∧
    S10StationaryInverseCrossing p P Fd b ∧
    (∀ (c : Space p.d) (ri ro : ℝ), 0 < ri → ri < ro →
      ∃ CA cA TA : ℝ, 0 < CA ∧ 0 < cA ∧ Real.exp (Real.exp 1) ≤ TA ∧
        ∀ t : ℝ≥0, ∀ T : ℝ, TA ≤ T →
          P.real {ω | acrossDist p.ξ.1 (sourceStationary p.ρ Fd t ω) c ro ri < b t / T} ≤
            CA * Real.exp (-cA * Real.log T ^ 2 / Real.log (Real.log T))) ∧
    S10StationaryEndpointMoments p P Fd b := by
  have hP := hW.isProbabilityMeasure
  choose Hs hHs using fun k : ℝ≥0 => exists_sharpVersion hW K k
  have hpQ2 : pm < 2 * annularQ K p.ξ.1 / p.ξ.1 := s07_pQ_of_delta p.ξ.2 hpm hδ0 hδ0'
  exact s10br_theorem_11_1 p hW K hF b hb hint hfrac Cn hCn hKb hbC htail hK hRK hRρ hρ hR hη
    hpm hp0 hp1 hθ1 hpSmall hθ rfl hQ hp8 hδ0 hδ0'
    (s07_referenceMomentInput_conv p.dimension hW K hF p.ρ hHs p.ξ.2 hQ hpm hpQ2) hK₁ hBb

/-- **SV-10.9 (real-depth large gap) for the actual stationary field**: for every `δ' > 0` there is
`M ≥ 1` with `c_s 2^{-(χ+δ')v} ≤ c_{s+v}` for every integer `s` and real `v ≥ M`, where `c` is the
lower `p₀`-quantile of the crossing of the shell `[R, 2R]` and `χ = 1 - ξ Q`. §7's large gap
(`s07_final_conv_crossingLargeGapInput`) is input-free. The remaining inputs are Lemma 5.2 for
the two thin shells `[√2 R, 2R]`, `[2R, 2√2 R]` about `0` (§5 / PR-SV-10-B2), and
`k c_n ≤ C_n` (Theorem 10.3, PR-SV-10-B2). -/
theorem s10br_real_depth_large_gap (p : Parameters) [NeZero p.d] {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex p.d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel p.d) {Fd : Ω → Distribution p.d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport p.ρ.1 ⊆ Metric.closedBall 0 Rρ)
    {R η pm : ℝ} (hR : 0 < R) (hη : 0 < η) (hpm : 0 < pm) {p0 θ : ℝ≥0∞} (hp0 : 0 < p0)
    (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7 ^ p.d * p0 ≤ θ ^ ((⌈2 * (5 * R + RK + (Rρ + 1)) / R⌉₊ + 1) ^ p.d))
    (hθ : (3 : ℝ≥0∞) ^ p.d * θ ≤ 2⁻¹)
    (Cn : ℕ → ℝ) (hCn : ∀ n, 0 < Cn n)
    (htail : ∀ ρo ρi : ℝ, 0 < ρi → ρi < ρo → S05InverseCrossingTailInput P
      (fun n ω => acrossDist p.ξ.1 (sourceStationary p.ρ Fd n ω) 0 ρo ρi) Cn)
    {k : ℝ} (hk : 0 < k)
    (hcomp : ∀ n : ℕ, k * s07CrossingQuantile P (srcX p.ρ Fd) p.ξ.1 R p0 n ≤ Cn n) :
    ∀ δ' : ℝ, 0 < δ' → ∃ M : ℕ, 1 ≤ M ∧ ∀ s : ℕ, ∀ v : ℝ, (M : ℝ) ≤ v →
      LQGMetric.lowerQuantile (P.map (fun ω => S07.shellCrossing p.ξ.1 R
          (sourceStationary p.ρ Fd s ω))) p0 *
          pow2 (-(1 - p.ξ.1 * annularQ K p.ξ.1 + δ') * v) ≤
        LQGMetric.lowerQuantile (P.map (fun ω => S07.shellCrossing p.ξ.1 R
          (sourceStationary p.ρ Fd ((s : ℝ) + v).toNNReal ω))) p0 := by
  have hP := hW.isProbabilityMeasure
  have hd : 0 < p.d := by have := p.dimension; omega
  choose Hs hHs using fun k : ℝ≥0 => exists_sharpVersion hW K k
  obtain ⟨Rρ', hRρ', hSupport⟩ := s10br_mollifier_support p.ρ
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2' : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs1 : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  exact s10_real_depth_large_gap_conv hd (Bridges.ConvolutionDecompositionInput_holds hW K hF p.ρ hHs)
    hRρ' hSupport (s10br_measX hF p.ρ) (s10br_measH hHs)
    (s10br_e21RealDepthSupMoment_sharp hW K hHs) p.ξ.2 hR hp0 hp1 Cn hCn
    (htail _ _ (by positivity) (by nlinarith)) (htail _ _ (by positivity) (by nlinarith)) hk
    hcomp (s07_final_conv_crossingLargeGapInput p.dimension hW K hF p.ρ hHs hK hRK hRρ hρ p.ξ.2
      hR hη hpm hp0 hp1 hθ1 hpSmall hθ)

end PositiveQMetric

#print axioms PositiveQMetric.s10br_endpointMoments_final
#print axioms PositiveQMetric.s10br_theorem_11_1_final
#print axioms PositiveQMetric.s10br_real_depth_large_gap
