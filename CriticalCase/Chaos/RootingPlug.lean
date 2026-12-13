import CriticalCase.Chaos.Rooting
import CriticalCase.Chaos.KilledPlug

/-!
# CH-ROOT, unconditional (orchestration step PLUG-10)

The CH-ROOT plan headline `lintegral_rooting_crit` (`planning/PACKETS-CD.md` §2.1, CH-ROOT card; ProbeC), obtained from the
conditional form `lintegral_rooting_crit_of` (`CriticalCase/Chaos/Rooting.lean`) by plugging in CH-NU's landed headline
`exists_barrierLimit` (`CriticalCase/Chaos/KilledPlug.lean`, PLUG-1). Per ruling CR17 the white-noise space ranges over
`Ω : Type` and the headline carries `(hd : 2 ≤ d)` (placed after `[IsProbabilityMeasure P]`, as proposed in the CH-ROOT GCR,
`planning/reports/P-CD-CH-ROOT.md`); otherwise the statement is the card's verbatim.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.Chaos

variable {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **CH-ROOT headline** (node `ext.chaos.rooting-ZL`; the critical rooting identity, CD (7.5)): for a critical barrier
limit `Z = Z^L` and a mark `U` independent of the band field,
`E ∫ Φ(x, H, U) Z(dx) = L ∫ dx E_{Q_L ⊗ P} Φ(x, H rooted at x along b, U)`. -/
theorem lintegral_rooting_crit [IsProbabilityMeasure P] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ)
    (hγd : γ ^ 2 = 2 * d) {L : ℝ} (hL : 0 < L) {Z : Ω → Measure (Rd d)} (hZm : Measurable Z)
    (hZ : ∀ᵐ ω ∂P, IsBarrierLimit d γ L (bandPathFun P W ω) (Z ω)) {Q : Measure C(ℝ≥0, ℝ)}
    (hQ : CriticalCase.Prob.IsQL L Q)
    {𝒰 : Type*} [MeasurableSpace 𝒰] {U : Ω → 𝒰} (hU : Measurable U)
    (hUind : ProbabilityTheory.Indep (MeasurableSpace.comap U inferInstance)
      (⨆ p : ℝ × Rd d, MeasurableSpace.comap (ConformalDimension.Chaos.bandField P W p.1 p.2) inferInstance) P)
    {Φ : Rd d → (ℝ × Rd d → ℝ) → 𝒰 → ℝ≥0∞}
    (hΦ : Measurable fun p : Rd d × (ℝ × Rd d → ℝ) × 𝒰 => Φ p.1 p.2.1 p.2.2) :
    ∫⁻ ω, ∫⁻ x, Φ x (fun p => ConformalDimension.Chaos.bandField P W p.1 p.2 ω) (U ω) ∂(Z ω) ∂P =
      ENNReal.ofReal L * ∫⁻ x, ∫⁻ b, ∫⁻ ω,
        Φ x (fun p => rootBand γ x (bandPathFun P W ω) (fun u => b u.toNNReal) p.1 p.2) (U ω) ∂P ∂Q ∂volume :=
  lintegral_rooting_crit_of exists_barrierLimit hd hW hγ hγd hL hZm hZ hQ hU hUind hΦ

end CriticalCase.Chaos
