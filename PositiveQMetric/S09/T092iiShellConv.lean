import PositiveQMetric.S09.T092iiShell
import PositiveQMetric.S05.B_ConvSteps

/-!
# T09-2ii (1b): the per-depth shell events for the convolution model, no input

The discharges of `simultaneous_shell_lower_conv` (`S05/B_ConvSteps.lean`) applied to
`t092ii_shell_lower_depth`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

/-- **The convolution model, no input.** -/
theorem t092ii_shell_lower_depth_conv {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [NeZero d]
    (P : Measure Ω) [IsProbabilityMeasure P]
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
    ∀ eta : ℝ, 0 < eta → eta ≤ delta / 3 →
      ∃ (Cw cw : ℝ) (k₁ : ℕ), 0 ≤ Cw ∧ 0 < cw ∧ ∀ k n : ℕ,
        ∃ E : Set Ω, MeasurableSet E ∧ (k ≤ n →
          P.real Eᶜ ≤ (if k < k₁ then 1 else shellFailureWeight d Cw cw k) ∧
          ∀ ω ∈ E,
            ShellChargeBound (weightedDistanceIn xi (convField ρ Fd n ω) univ) Kc a₁ a₂ k
              (fun x => crossingEnvelope (lowCrossingQuantile P (convField ρ Fd) xi p₀ R)
                  (1 - xi * Qa - eta) n *
                Real.exp (-(xi * Qa + delta) * k * Real.log 2) *
                  Real.exp (xi * Hs (k : ℝ≥0) x ω)) ∧
            ∀ x ∈ Kc, ∀ y ∈ Tpoly k x, |Hs (k : ℝ≥0) y ω - Hs (k : ℝ≥0) x ω| ≤ delta * k) :=
  t092ii_shell_lower_depth (Nat.pos_of_ne_zero (NeZero.ne d)) P hW (convField ρ Fd)
    (measurable_convField hF ρ) _ _ (convSplit_holds hW K hH hF ρ hRK0 hK hRρ0 hRρ)
    (finiteCutoffDistanceInput_holds d) hxi hR hp₀ hp₁ htheta hcount hsmall hM
    (coarseInfimumTail_conv hW K hH hF ρ _ (B_isBounded_obox 0 M))
    ha₁ hκ hgap hA (fun m : ℕ => Hs (m : ℝ≥0)) Kc hRK hKc Tpoly
    (coarseShellOscillation_conv hW K ρ _ (B_sharpNat_isSharpVersion hH) Kc hRK hKc
      (by linarith) hRt hAt Tpoly hT)
    Qa hdelta

end PositiveQMetric

#print axioms PositiveQMetric.t092ii_shell_lower_depth_conv
