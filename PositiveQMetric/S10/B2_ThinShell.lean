import PositiveQMetric.S05.B_ConvSteps
import PositiveQMetric.S05.ConvolutionField
import PositiveQMetric.S07.BridgedConvolution
import PositiveQMetric.S10.Inputs

/-!
# §10's input `S05InverseCrossingTailInput`, proved for the actual stationary field

Packet PR-SV-10-B2. §10's named input `S05InverseCrossingTailInput` (`S10/Inputs.lean`;
producing steps SV-05.4–05.5, Lemma 5.2 / (5.5), text lines 1221–1226: "For every fixed
nondegenerate annulus A, `P[D_n(across A) < e^{-t} C_n] ≤ C_A exp(-c_A t²/log(t+2))` for
sufficiently large t, uniformly in n") is proved here for the actual stationary convolution
field `X_n = sourceStationary ρ Fd n` (F-0), for **every** cubical annulus (any center, any
radii `0 ≤ ρᵢ < ρₒ`), from §5's landed, input-free `crossing_inverse_tail_conv`
(`S05/B_ConvSteps.lean`, PR-SV-05-B).

The envelope `C_n` is §7's literal crossing envelope (5.2)/(7.1) at a natural shell radius
`R ≥ 1` (the paper fixes `R` large, `R = 4·2^{k₀}` in Lemma 10.1):
`C_n = crossingEnvelope (s07CrossingQuantile P X ξ R p₀) (χ - η)`, the very envelope of §7's
bridged forms (`bridged_conv_*`, `S07/BridgedConvolution.lean`) and of Theorem 10.3; the
identification of §7's quantile `s07CrossingQuantile` with §5's `lowCrossingQuantile` is
`s10b2_crossingQuantile_eq` (definitional).

`s10b2_exists_params` fixes one admissible pair `(p₀, θ)` satisfying at once §5's smallness
condition (split range `R_K + R_ρ + 1`, exponent `s10b2N5`) and §7's condition
`7^d p₀ ≤ θ^{N₇}` (`s10b2N7`), with `p₀ ≤ 1/2` (used by (5.1)).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- §7's literal crossing quantile at a natural shell radius `R` is §5's low crossing
quantile. -/
theorem s10b2_crossingQuantile_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ρ : Mollifier d) (Fd : Ω → Distribution d) (ξ p₀ : ℝ) (R : ℕ) :
    s07CrossingQuantile P (srcX ρ Fd) ξ R (ENNReal.ofReal p₀) =
      lowCrossingQuantile P (convField ρ Fd) ξ p₀ R := by
  funext n
  simp only [s07CrossingQuantile, lowCrossingQuantile, S07.shellCrossing, srcX, convField,
    sourceStationary]

/-- §7's smallness exponent at shell radius `R` (`R_ρ + 1`: §7's mollifier radius). -/
def s10b2N7 (d R : ℕ) (RK Rρ : ℝ) : ℕ := (⌈2 * (5 * (R : ℝ) + RK + (Rρ + 1)) / R⌉₊ + 1) ^ d

/-- §5's smallness exponent at shell radius `R` (split range `R_K + R_ρ + 1`). -/
def s10b2N5 (d R : ℕ) (RK Rρ : ℝ) : ℕ := (⌈2 * (2 * (R : ℝ) + (RK + (Rρ + 1)))⌉₊ + 1) ^ d

/-- One admissible pair `(p₀, θ)` for §§5 and 7 at shell radius `R`: `θ = (2·3^d)⁻¹` and
`p₀ = θ^N / (2·7^d)` with `N` the larger of §5's and §7's exponents. -/
theorem s10b2_exists_params (d R : ℕ) (RK Rρ : ℝ) :
    ∃ (p₀ : ℝ) (θ : ℝ≥0∞), 0 < p₀ ∧ p₀ ≤ 1 / 2 ∧ θ ≤ 1 ∧ (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹ ∧
      (7 : ℝ≥0∞) ^ d * ENNReal.ofReal p₀ ≤ θ ^ s10b2N7 d R RK Rρ ∧
      ENNReal.ofReal p₀ ≤ θ ^ s10b2N5 d R RK Rρ := by
  set N7 : ℕ := s10b2N7 d R RK Rρ with hN7
  set N5 : ℕ := s10b2N5 d R RK Rρ with hN5
  set N : ℕ := max N5 N7 with hN
  set θr : ℝ := 1 / (2 * 3 ^ d) with hθr
  have hθr0 : 0 < θr := by positivity
  have hθr1 : θr ≤ 1 := by
    rw [hθr, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
    linarith
  set p₀ : ℝ := θr ^ N / (2 * 7 ^ d) with hp₀
  have hT0 : 0 < θr ^ N := pow_pos hθr0 _
  have hT1 : θr ^ N ≤ 1 := pow_le_one₀ hθr0.le hθr1
  have h7 : (1 : ℝ) ≤ 7 ^ d := one_le_pow₀ (by norm_num)
  have hp₀T : p₀ ≤ θr ^ N := by
    rw [hp₀, div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨p₀, ENNReal.ofReal θr, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp₀, div_le_iff₀ (by positivity)]
    nlinarith
  · exact ENNReal.ofReal_le_one.mpr hθr1
  · have h3 : (3 : ℝ≥0∞) ^ d = ENNReal.ofReal ((3 : ℝ) ^ d) := by
      rw [ENNReal.ofReal_pow (by norm_num)]
      norm_num
    rw [h3, ← ENNReal.ofReal_mul (by positivity), hθr,
      show (3 : ℝ) ^ d * (1 / (2 * 3 ^ d)) = 2⁻¹ by field_simp]
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  · have h7e : (7 : ℝ≥0∞) ^ d = ENNReal.ofReal ((7 : ℝ) ^ d) := by
      rw [ENNReal.ofReal_pow (by norm_num)]
      norm_num
    rw [h7e, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow hθr0.le]
    apply ENNReal.ofReal_le_ofReal
    have hle : θr ^ N ≤ θr ^ N7 := pow_le_pow_of_le_one hθr0.le hθr1 (le_max_right _ _)
    rw [hp₀, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  · rw [← ENNReal.ofReal_pow hθr0.le]
    apply ENNReal.ofReal_le_ofReal
    have hle : θr ^ N ≤ θr ^ N5 := pow_le_pow_of_le_one hθr0.le hθr1 (le_max_left _ _)
    linarith

/-- A cube about any center lies in an integer open cube about `0`. -/
theorem s10b2_cbox_subset_obox (z : Space d) (r : ℝ) :
    cbox z r ⊆ obox (0 : Space d) (⌈‖z‖ + r⌉₊ + 1 : ℕ) := by
  intro x hx i
  have hxi := hx i
  have hzi : |z i| ≤ ‖z‖ := by
    have h := PiLp.norm_apply_le z i
    rwa [Real.norm_eq_abs] at h
  have hc : ‖z‖ + r ≤ (⌈‖z‖ + r⌉₊ : ℝ) := Nat.le_ceil _
  simp only [PiLp.zero_apply, sub_zero]
  push_cast
  calc |x i| = |(x i - z i) + z i| := by ring_nf
    _ ≤ |x i - z i| + |z i| := abs_add_le _ _
    _ ≤ r + ‖z‖ := add_le_add hxi hzi
    _ < (⌈‖z‖ + r⌉₊ : ℝ) + 1 := by linarith

/-- **Lemma 5.2 / (5.5) for the actual stationary convolution field, every cubical annulus,
no input.** For every white noise, kernel, fine version, sharp versions and mollifier, every
natural shell radius `R ≥ 1` and admissible `(p₀, θ)` of §5 at `R`, every slope `χ`, slack `η`, center `z` and
radii `0 ≤ ρᵢ < ρₒ`: the crossing of the annulus `cbox z ρₒ \ obox z ρᵢ` satisfies
§10's `S05InverseCrossingTailInput` with §7's crossing envelope `C_n`. -/
theorem s10b2_crossingTail_source [NeZero d] {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    {ξ : ℝ} (hξ : 0 < ξ) {R : ℕ} (hR : 0 < R) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {θ : ℝ≥0∞} (hθ1 : θ ≤ 1) (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hsmall5 : ENNReal.ofReal p₀ ≤ θ ^ s10b2N5 d R RK Rρ)
    (χ η : ℝ) (z : Space d) {ρi ρo : ℝ} (hρi : 0 ≤ ρi) (hρio : ρi < ρo) :
    S05InverseCrossingTailInput P
      (fun n ω => acrossDist ξ (sourceStationary ρ Fd n ω) z ρo ρi)
      (crossingEnvelope (s07CrossingQuantile P (srcX ρ Fd) ξ R (ENNReal.ofReal p₀)) (χ - η)) := by
  have hρ' : ∀ v, Rρ + 1 ≤ ‖v‖ → ρ.1 v = 0 := mollifier_support_radius ρ hρ
  obtain ⟨CA, hCA, cA, hcA, tA, htA, h⟩ := crossing_inverse_tail_conv P hW K hH hF ρ hRK hK
    (by linarith) hρ' hξ hR hp₀ hp₁ hθ1 hθ hsmall5
    (M := ⌈‖z‖ + ρo⌉₊ + 1) (by omega) z hρi hρio (s10b2_cbox_subset_obox z ρo) χ η
  refine ⟨CA, hCA, cA, hcA, tA, htA, fun n t ht => ?_⟩
  rw [s10b2_crossingQuantile_eq]
  exact h n t ht

end PositiveQMetric

#print axioms PositiveQMetric.s10b2_crossingQuantile_eq
#print axioms PositiveQMetric.s10b2_exists_params
#print axioms PositiveQMetric.s10b2_crossingTail_source
