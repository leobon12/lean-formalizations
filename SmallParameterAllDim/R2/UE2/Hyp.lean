import HigherDimLQGContinuity.Core.Interfaces
import HigherDimLQGMetric.Shell.Defs
import HigherDimLQGMetric.B3.Interfaces

/-!
# The named window inputs of the `d = 2` fork of Lemma 2.1 (packet RB-UE2, route R2)

HigherDimLQGContinuity (HDLC) proves Lemma 2.1 (`UniformEstimates d ξ̄ s`) in `Continuum/` and `Lemma21/` from a
convolution-LFPP window `UHyp d κ b μ ξ` and the two Fatou outputs `continuum_fatou`, `continuum_invCross`
(`Fatou/Main.lean`), which need `3 ≤ d` (κ-LFPP convergence). The fork in `R2/UE2/` replaces

* `(hd : 3 ≤ d) {κ} (hκ) (hC1) (hC2)` by `(hd : 2 ≤ d) {W : ℝ → Prop}` and `(hW : WinHyp d b μ W)`,
* `UHyp d κ b μ ξ` by `W ξ`,
* `continuum_fatou` / `continuum_invCross` by the fields `WinHyp.fatou` / `WinHyp.invCross`
  (wrappers `continuum_fatou₂`, `continuum_invCross₂` with HDLC's argument order),
* `hξ.base.xi_pos`, `hξ.le_b`, `hξ.gap`, `fatou_subcritical hξ` by `hW.pos hξ`, `hW.le_b hξ`, `hW.gap hξ`,
  `⟨hW.pos hξ, hW.sub hξ⟩`.

`WinHyp d b μ W` lists exactly what the HDLC chain uses about its window: positivity, `ξ ≤ b`, the subcritical gap
`μ ≤ ξ (Q(ξ) - √(2d))`, subcriticality, the Fatou envelope for every `(σ, p)` with `σ < μ`, `32 p b ≤ √(2d)` (HDLC's
constraints), and inverse annulus-crossing moments of **every** order `q > 0` on the whole window. It is discharged at
`d = 2` in `R2/UE2/Main.lean` (window `(0, ξ₀]`) from RB-FAT2's `fatou_two` and this packet's `invCrossAll_two`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace SmallParameterAllDim.R2.UE2

open HigherDimLQGContinuity HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)

/-- The window inputs of the HDLC Lemma 2.1 chain (see the module docstring). -/
structure WinHyp (d : ℕ) (b μ : ℝ) (W : ℝ → Prop) : Prop where
  pos : ∀ {ξ : ℝ}, W ξ → 0 < ξ
  le_b : ∀ {ξ : ℝ}, W ξ → ξ ≤ b
  gap : ∀ {ξ : ℝ}, W ξ → μ ≤ ξ * (distExp d ξ - Real.sqrt (2 * d))
  sub : ∀ {ξ : ℝ}, W ξ → Real.sqrt (2 * d) < distExp d ξ
  fatou : ∀ σ p : ℝ, 0 < σ → σ < μ → 0 < p → 32 * p * b ≤ Real.sqrt (2 * d) →
    ∃ C A : ℝ, ∀ ξ : ℝ, W ξ → ∀ D : DistRd d → ContMetric d,
      IsStrongExpMetric d ξ (distExp d ξ) D →
      Integrable (fun g => Real.log ((D g).1 (0, e₁ d))) (normLGFLaw d) ∧
      ∀ R : ℝ, 1 ≤ R → ∃ H : DistRd d → ℝ, Measurable H ∧ (∀ g, 1 ≤ H g) ∧
        (∫⁻ g, ENNReal.ofReal (H g ^ p) ∂(normLGFLaw d) ≤ ENNReal.ofReal (C * (1 + R) ^ A)) ∧
        ∀ᵐ g ∂(normLGFLaw d), ∀ z ∈ closedBall (0 : Rd d) R, ∀ s ∈ Ioc (0 : ℝ) 1,
          internalDiamRd (rho D g) (ball z s) (ball z (2 * s)) ≤ ENNReal.ofReal (H g * s ^ σ)
  invCross : ∀ (z : Rd d) (a c q : ℝ), 0 < a → a < c → 0 < q → ∃ C : ℝ, ∀ ξ : ℝ, W ξ →
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      ∫⁻ g, (acrossDist (rho D g) z a c)⁻¹ ^ q ∂(normLGFLaw d) ≤ ENNReal.ofReal C

/-- The window replacement of `fatou_subcritical`. -/
theorem WinHyp.subcrit {d : ℕ} {b μ : ℝ} {W : ℝ → Prop} (hW : WinHyp d b μ W) {ξ : ℝ} (hξ : W ξ) :
    0 < ξ ∧ Real.sqrt (2 * d) < distExp d ξ :=
  ⟨hW.pos hξ, hW.sub hξ⟩

/-- HDLC's `continuum_fatou` (`Fatou/Main.lean:17`) with its hypotheses replaced by the window inputs. -/
theorem continuum_fatou₂ {d : ℕ} (_hd : 2 ≤ d) {W : ℝ → Prop}
    {b μ σ p : ℝ} (_hb : 0 < b) (_hμ : 0 < μ) (_hμ1 : μ ≤ 1) (hW : WinHyp d b μ W)
    (hσ : 0 < σ) (hσμ : σ < μ) (hp : 0 < p) (hpb : 32 * p * b ≤ Real.sqrt (2 * d)) :
    ∃ C A : ℝ, ∀ ξ : ℝ, W ξ → ∀ D : DistRd d → ContMetric d,
      IsStrongExpMetric d ξ (distExp d ξ) D →
      Integrable (fun g => Real.log ((D g).1 (0, e₁ d))) (normLGFLaw d) ∧
      ∀ R : ℝ, 1 ≤ R → ∃ H : DistRd d → ℝ, Measurable H ∧ (∀ g, 1 ≤ H g) ∧
        (∫⁻ g, ENNReal.ofReal (H g ^ p) ∂(normLGFLaw d) ≤
          ENNReal.ofReal (C * (1 + R) ^ A)) ∧
        ∀ᵐ g ∂(normLGFLaw d), ∀ z ∈ closedBall (0 : Rd d) R,
          ∀ s ∈ Ioc (0 : ℝ) 1,
            internalDiamRd (rho D g) (ball z s) (ball z (2 * s)) ≤
              ENNReal.ofReal (H g * s ^ σ) :=
  hW.fatou σ p hσ hσμ hp hpb

/-- HDLC's `continuum_invCross` (`Fatou/Main.lean:55`) with its hypotheses replaced by the window inputs. -/
theorem continuum_invCross₂ {d : ℕ} (_hd : 2 ≤ d) {W : ℝ → Prop}
    {b μ : ℝ} (_hb : 0 < b) (_hμ : 0 < μ) (_hμ1 : μ ≤ 1) (hW : WinHyp d b μ W)
    (z : Rd d) {a c q : ℝ} (ha : 0 < a) (hac : a < c) (hq : 0 < q) :
    ∃ C : ℝ, ∀ ξ : ℝ, W ξ → ∀ D : DistRd d → ContMetric d,
      IsStrongExpMetric d ξ (distExp d ξ) D →
      ∫⁻ g, (acrossDist (rho D g) z a c)⁻¹ ^ q ∂(normLGFLaw d) ≤
        ENNReal.ofReal C :=
  hW.invCross z a c q ha hac hq

end SmallParameterAllDim.R2.UE2
