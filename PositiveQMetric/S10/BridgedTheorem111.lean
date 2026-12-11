import PositiveQMetric.S10.BridgedCore
import PositiveQMetric.Interfaces.I06Close

/-!
# Theorem 11.1, items 1–3, for the actual stationary field (reduced form)

Packet PR-SV-10 (round 2, bridged forms). Paper Theorem 11.1, text lines 2074–2092; blueprint
steps SV-10.8, SV-10.10, SV-10.11, SV-10.12.

`s10br_theorem_11_1` states items 1–3 for the stationary convolution field
`X_t = mollify ρ 2^{-t} Fd` of an actual white noise, for a positive normalizer `b`:

1. (11.1) at all real cutoffs `0 ≤ s ≤ t`, for every `η > 0`;
2. for every fixed cubical annulus, `sup_t E[(b_t/D_t(across A))^q] < ∞` for every `q > 0`
   (I06's `S10StationaryInverseCrossing`, derived by `i06_stationary_inverse_of_s10` from
   §10's `s10_real_inverse_moment_gen`), and the tail
   `P[D_t(across A) < b_t/T] ≤ C exp(-c(log T)²/log log T)` (`s10br_inverseTail`);
3. uniform `2q` moments and (11.2) (I06's `S10StationaryEndpointMoments`,
   `s10br_endpointMoments`).

Inputs: the normalizer comparisons `b_n ≤ K C_n`, `B_n ≤ K₁ b_n`, the integer ratios and the
fractional bridge (SV-10.7/10.8/10.10 for the actual field: PR-SV-10-B2's `B2_Normalizers.lean`,
which carries §6 and the SV-10.6 output), Lemma 5.2 for annuli about `0` (§5's
`crossing_inverse_tail_conv`; PR-SV-10-B2's `s10b2_crossingTail_source`), and §6's
`S06ReferenceMomentInput` (through §7's `bridged_conv_shortBridgeInput_s04`). Every field-level
input (E-21, (2.10), the Gaussian coarse tail, measurability) is proved.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set
open HigherDimLFPP
open HigherDimLQGMetric.DGZ
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces

variable {d : ℕ}

/-- **(11.1) at all real cutoffs**, two-sided, from the integer ratios and the fractional
bridge. -/
theorem s10br_real_ratios (p : Parameters) (b : ℝ≥0 → ℝ) (hb : ∀ t, 0 < b t)
    (hint : S10StationaryIntegerRatios p b) (hfrac : S10StationaryFractionalBridge b) :
    ∀ η : ℝ, 0 < η → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      c * pow2 ((χ p - η) * (t - s)) ≤ s10brR b s / s10brR b t ∧
        s10brR b s / s10brR b t ≤ C * pow2 ((χ p + η) * (t - s)) := by
  intro η hη
  obtain ⟨clo, chi, hclo, hchi, hr⟩ := hint η hη
  obtain ⟨kf, Kf, hkf, hKf, hfr⟩ := hfrac
  have hnat : ∀ n : ℕ, s10brR b n = b n := fun n => by
    unfold s10brR; rw [Real.toNNReal_natCast]
  exact s10_real_ratios_of_fractional_bridge (s10brR b) (fun t _ => hb _) hkf hKf hclo hchi
    (fun n θ hθ0 hθ1 => by
      have hθ' : θ.toNNReal ≤ 1 := by
        rw [Real.toNNReal_le_iff_le_coe]; simpa using hθ1
      have e : s10brR b ((n : ℝ) + θ) = b ((n : ℝ≥0) + θ.toNNReal) := by
        unfold s10brR
        rw [Real.toNNReal_add (Nat.cast_nonneg n) hθ0, Real.toNNReal_natCast]
      rw [e, hnat]
      exact hfr n θ.toNNReal hθ')
    (fun i j hij => by
      obtain ⟨h1, h2⟩ := hr i j hij
      rw [hnat, hnat]
      exact ⟨h1, h2⟩)

/-- **Theorem 11.1, items 1–3, for the actual stationary convolution field**, reduced to the
normalizer comparisons (PR-SV-10-B2), Lemma 5.2 (§5) and §6's reference-moment input. -/
theorem s10br_theorem_11_1 (p : Parameters) [NeZero p.d] {Ω : Type} [MeasurableSpace Ω]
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
    {Q R η pm : ℝ} (hR : 0 < R) (hη : 0 < η) (hpm : 0 < pm) {p0 θ : ℝ≥0∞} (hp0 : 0 < p0)
    (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7 ^ p.d * p0 ≤ θ ^ ((⌈2 * (5 * R + RK + (Rρ + 1)) / R⌉₊ + 1) ^ p.d))
    (hθ : (3 : ℝ≥0∞) ^ p.d * θ ≤ 2⁻¹)
    (hQa : Q = annularQ K p.ξ.1) (hQ : 0 < Q) (hp8 : pm < 1 / 8) {δ0 : ℝ} (hδ0 : 0 < δ0)
    (hδ0' : δ0 < p.ξ.1 * Q - 2 * pm * p.ξ.1 ^ 2)
    (hMoment : S06ReferenceMomentInput P (fun n x ω => srcX p.ρ Fd n ω x) p.ξ.1 pm Q)
    {K₁ : ℝ} (hK₁ : 0 < K₁)
    (hBb : ∀ n : ℕ, s07Envelope P (srcX p.ρ Fd) p.ξ.1 pm Q R η p0 n ≤ K₁ * b n) :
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
  refine ⟨s10br_real_ratios p b hb hint hfrac, ?_, fun c ri ro hri hro =>
    s10br_inverseTail hW K hF p.ρ p.ξ.2 Cn hCn htail b hb hfrac hKb hbC c hri hro, ?_⟩
  · exact i06_stationary_inverse_of_s10 p hW K hF hHs (s10br_e21RealDepthSupMoment_sharp hW K hHs)
      b hb Cn hCn htail ⟨Kb, hKb, hbC⟩ hfrac
  · exact s10br_endpointMoments p hW K hF hK hRK hRρ hρ hR hη hpm hp0 hp1 hθ1 hpSmall hθ hQa hQ
      hp8 hδ0 hδ0' hMoment b hb hK₁ hBb hint hfrac

end PositiveQMetric

#print axioms PositiveQMetric.s10br_real_ratios
#print axioms PositiveQMetric.s10br_theorem_11_1
