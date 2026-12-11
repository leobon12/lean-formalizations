import PositiveQMetric.S05.B_ConvUnconditional

/-!
# SV-05.4–SV-05.7 for the actual convolution field, with no input (second prover)

Convolution-model instances (`X_n = convField ρ Fd`, `G = convCoarse`, `F = convFine`, the
sharp `H_k = Hs k` as barrier field) of PR-SV-05's `fine_shell_detection_across` (SV-05.4),
`crossing_inverse_tail` ((5.5), SV-05.5), `crossing_inverse_moment` (SV-05.6) and
`simultaneous_shell_lower` ((5.6), SV-05.7). Every input is discharged:
`convSplit_holds` (F-0 / PR-SV-05 split with range `R_K + R_ρ`),
`finiteCutoffDistanceInput_holds` (S04), `coarseInfimumTail_conv` (E-21 full infimum +
`convCoarse_infimum_tail`), `coarseShellOscillation_conv` (E-21 (2.14) + mollifier positivity).
The source's parameter choices (`R`, `p₀`, `θ`, `M`, radii) remain hypotheses, with the
split range `B = R_K + R_ρ` in `hsmall`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-- **SV-05.4, convolution model, no input** (annular form). -/
theorem fine_shell_detection_across_conv [NeZero d] (P : Measure Ω) [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {R_K : ℝ} (hRK0 : 0 ≤ R_K) (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0)
    {Rρ : ℝ} (hRρ0 : 0 ≤ Rρ) (hRρ : ∀ v, Rρ ≤ ‖v‖ → ρ.1 v = 0)
    {xi : ℝ} (hxi : 0 ≤ xi) {R : ℕ} (hR : 0 < R) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {theta : ℝ≥0∞} (htheta : theta ≤ 1) (hcount : (3 : ℝ≥0∞) ^ d * theta ≤ 2⁻¹)
    (hsmall : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + (R_K + Rρ))⌉₊ + 1) ^ d))
    {M : ℕ} (hM : 1 ≤ M) (z : Space d) {ρi ρo : ℝ} (hρi : 0 ≤ ρi) (hρ : ρi < ρo)
    (hA : cbox z ρo ⊆ obox (0 : Space d) M) :
    ∃ CA : ℝ, 0 < CA ∧ ∃ cA : ℝ, 0 < cA ∧ ∃ ellA : ℕ, ∀ ell n : ℕ, ellA ≤ ell → ell ≤ n →
      ∃ E : Set Ω, MeasurableSet E ∧
        P.real Eᶜ ≤ CA * Real.exp ((d : ℝ) * ell * Real.log 2 - cA * (2 : ℝ) ^ ell) ∧
        ∀ ω ∈ E, ∀ m : ℝ, (∀ x ∈ obox (0 : Space d) M,
            m ≤ convCoarse ρ (fun m : ℕ => Hs (m : ℝ≥0)) (fun k => hH (k : ℝ≥0)) ell n ω x) →
          rscale ell * lowCrossingQuantile P (convField ρ Fd) xi p₀ R (n - ell) *
              Real.exp (xi * m) ≤
            acrossDist xi (convField ρ Fd n ω) z ρo ρi :=
  fine_shell_detection_across (Nat.pos_of_ne_zero (NeZero.ne d)) P hW (convField ρ Fd)
    (measurable_convField hF ρ) _ _ (convSplit_holds hW K hH hF ρ hRK0 hK hRρ0 hRρ)
    (finiteCutoffDistanceInput_holds d) hxi hR hp₀ hp₁ htheta hcount hsmall hM z hρi hρ hA

/-- **SV-05.5, (5.5), convolution model, no input.** -/
theorem crossing_inverse_tail_conv [NeZero d] (P : Measure Ω) [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {R_K : ℝ} (hRK0 : 0 ≤ R_K) (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0)
    {Rρ : ℝ} (hRρ0 : 0 ≤ Rρ) (hRρ : ∀ v, Rρ ≤ ‖v‖ → ρ.1 v = 0)
    {xi : ℝ} (hxi : 0 < xi) {R : ℕ} (hR : 0 < R) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {theta : ℝ≥0∞} (htheta : theta ≤ 1) (hcount : (3 : ℝ≥0∞) ^ d * theta ≤ 2⁻¹)
    (hsmall : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + (R_K + Rρ))⌉₊ + 1) ^ d))
    {M : ℕ} (hM : 1 ≤ M)
    (z : Space d) {ρi ρo : ℝ} (hρi : 0 ≤ ρi) (hρ : ρi < ρo)
    (hA : cbox z ρo ⊆ obox (0 : Space d) M) (chiA eta : ℝ) :
    ∃ CA : ℝ, 0 < CA ∧ ∃ cA : ℝ, 0 < cA ∧ ∃ tA : ℝ, 2 ≤ tA ∧
      ∀ n : ℕ, ∀ t : ℝ, tA ≤ t →
        P.real {ω | acrossDist xi (convField ρ Fd n ω) z ρo ρi <
            Real.exp (-t) * crossingEnvelope (lowCrossingQuantile P (convField ρ Fd) xi p₀ R)
              (chiA - eta) n} ≤
          CA * Real.exp (-cA * t ^ 2 / Real.log (t + 2)) :=
  crossing_inverse_tail (Nat.pos_of_ne_zero (NeZero.ne d)) P hW (convField ρ Fd)
    (measurable_convField hF ρ) _ _ (convSplit_holds hW K hH hF ρ hRK0 hK hRρ0 hRρ)
    (finiteCutoffDistanceInput_holds d) hxi hR hp₀ hp₁ htheta hcount hsmall hM
    (coarseInfimumTail_conv hW K hH hF ρ _ (B_isBounded_obox 0 M)) z hρi hρ hA chiA eta

/-- **SV-05.6, all inverse moments, convolution model, no input.** -/
theorem crossing_inverse_moment_conv [NeZero d] (P : Measure Ω) [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {R_K : ℝ} (hRK0 : 0 ≤ R_K) (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0)
    {Rρ : ℝ} (hRρ0 : 0 ≤ Rρ) (hRρ : ∀ v, Rρ ≤ ‖v‖ → ρ.1 v = 0)
    {xi : ℝ} (hxi : 0 < xi) {R : ℕ} (hR : 0 < R) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {theta : ℝ≥0∞} (htheta : theta ≤ 1) (hcount : (3 : ℝ≥0∞) ^ d * theta ≤ 2⁻¹)
    (hsmall : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + (R_K + Rρ))⌉₊ + 1) ^ d))
    {M : ℕ} (hM : 1 ≤ M)
    (z : Space d) {ρi ρo : ℝ} (hρi : 0 ≤ ρi) (hρ : ρi < ρo)
    (hA : cbox z ρo ⊆ obox (0 : Space d) M) (chiA eta : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ Mmom : ℝ, 0 < Mmom ∧ ∀ n : ℕ,
      Integrable (fun ω => (crossingEnvelope (lowCrossingQuantile P (convField ρ Fd) xi p₀ R)
        (chiA - eta) n / acrossDist xi (convField ρ Fd n ω) z ρo ρi) ^ s) P ∧
      (∫ ω, (crossingEnvelope (lowCrossingQuantile P (convField ρ Fd) xi p₀ R) (chiA - eta) n /
        acrossDist xi (convField ρ Fd n ω) z ρo ρi) ^ s ∂P) ≤ Mmom :=
  crossing_inverse_moment (Nat.pos_of_ne_zero (NeZero.ne d)) P hW (convField ρ Fd)
    (measurable_convField hF ρ) _ _ (convSplit_holds hW K hH hF ρ hRK0 hK hRρ0 hRρ)
    (finiteCutoffDistanceInput_holds d) hxi hR hp₀ hp₁ htheta hcount hsmall hM
    (coarseInfimumTail_conv hW K hH hF ρ _ (B_isBounded_obox 0 M)) z hρi hρ hA chiA eta hs

/-- **SV-05.7, (5.6) and the simultaneous assertion of Lemma 5.2, convolution model, no
input.** The shell charges are for the convolution `D_n`; the barrier field is the sharp
`H_k`; the polynomial neighbourhoods are any `Tpoly k x ⊆ cbox x (Rt (1+k)^At 2^-k)`. -/
theorem simultaneous_shell_lower_conv [NeZero d] (P : Measure Ω) [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {R_K : ℝ} (hRK0 : 0 ≤ R_K) (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0)
    {Rρ : ℝ} (hRρ0 : 0 ≤ Rρ) (hRρ : ∀ v, Rρ ≤ ‖v‖ → ρ.1 v = 0)
    {xi : ℝ} (hxi : 0 < xi) {R : ℕ} (hR : 0 < R) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {theta : ℝ≥0∞} (htheta : theta ≤ 1) (hcount : (3 : ℝ≥0∞) ^ d * theta ≤ 2⁻¹)
    (hsmall : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + (R_K + Rρ))⌉₊ + 1) ^ d))
    {M : ℕ} (hM : 1 ≤ M)
    {a₁ a₂ κ : ℝ} (ha₁ : 0 ≤ a₁) (hκ : 0 < κ) (hgap : a₁ + κ < a₂ - κ)
    (hA : cbox (0 : Space d) (a₂ - κ) ⊆ obox (0 : Space d) M)
    (Kc : Set (Space d)) {RK : ℝ} (hRK : 0 ≤ RK) (hKc : Kc ⊆ cbox (0 : Space d) RK)
    {Rt At : ℝ} (hRt : 0 ≤ Rt) (hAt : 0 ≤ At) (Tpoly : ℕ → Space d → Set (Space d))
    (hT : ∀ k x, Tpoly k x ⊆ cbox x (Rt * (1 + (k : ℝ)) ^ At * rscale k))
    (Qa : ℝ) {delta : ℝ} (hdelta : 0 < delta) :
    ∃ eta0 : ℝ, 0 < eta0 ∧ ∀ eta : ℝ, 0 < eta → eta ≤ eta0 →
      ∃ err : ℕ → ℝ, (∀ m, 0 ≤ err m) ∧ Tendsto err atTop (𝓝 0) ∧ ∀ m n : ℕ, m ≤ n →
        ∃ Gev : Set Ω, MeasurableSet Gev ∧ 1 - err m ≤ P.real Gev ∧
          ∀ ω ∈ Gev, ∀ k : ℕ, m ≤ k → k ≤ n →
            ShellChargeBound (weightedDistanceIn xi (convField ρ Fd n ω) univ) Kc a₁ a₂ k
              (fun x => crossingEnvelope (lowCrossingQuantile P (convField ρ Fd) xi p₀ R)
                  (1 - xi * Qa - eta) n *
                Real.exp (-(xi * Qa + delta) * k * Real.log 2) *
                  Real.exp (xi * Hs (k : ℝ≥0) x ω)) ∧
            ∀ x ∈ Kc, ∀ y ∈ Tpoly k x, |Hs (k : ℝ≥0) y ω - Hs (k : ℝ≥0) x ω| ≤ delta * k :=
  simultaneous_shell_lower (Nat.pos_of_ne_zero (NeZero.ne d)) P hW (convField ρ Fd)
    (measurable_convField hF ρ) _ _ (convSplit_holds hW K hH hF ρ hRK0 hK hRρ0 hRρ)
    (finiteCutoffDistanceInput_holds d) hxi hR hp₀ hp₁ htheta hcount hsmall hM
    (coarseInfimumTail_conv hW K hH hF ρ _ (B_isBounded_obox 0 M))
    ha₁ hκ hgap hA (fun m : ℕ => Hs (m : ℝ≥0)) Kc hRK hKc Tpoly
    (coarseShellOscillation_conv hW K ρ _ (B_sharpNat_isSharpVersion hH) Kc hRK hKc
      (by linarith) hRt hAt Tpoly hT)
    Qa hdelta

end PositiveQMetric

#print axioms PositiveQMetric.fine_shell_detection_across_conv
#print axioms PositiveQMetric.crossing_inverse_tail_conv
#print axioms PositiveQMetric.crossing_inverse_moment_conv
#print axioms PositiveQMetric.simultaneous_shell_lower_conv
