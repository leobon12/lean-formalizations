import LBMHigherDim.LBM.Final

/-!
# Provider of the frozen theorem `lbm_a1`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/LbmA1.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.lbm_a1_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/TierA.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.lbm_a1' LBMHigherDim.lbmAsmInputs` (`LBMHigherDim.LBM.Final`, LBM-ASM, LBM-ASM2 (L46, L48, L51; `lbmAsmInputs`, `LBM/Final.lean`)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.lbm_a1_impl` applied to the explicit binder names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d} {γ : ℝ}

/-- **(a1)** Strict-sense PCAF: ball bounds with every exponent `a < a_α = d + α²/2 − √(2d)α`, bounded continuous potentials
`g_R[µ]`, `F` a strict PCAF satisfying (5.6), and uniqueness among strict PCAFs satisfying (5.6). -/
theorem lbm_a1_impl (hγ : Subcritical d γ) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P,
      (∀ a : ℝ, a < d + GMCTilings.alpha d γ ^ 2 / 2 - Real.sqrt (2 * d) * GMCTilings.alpha d γ →
        IsLocalPowerBound (lbmGMC d γ (h ω)) a) ∧
      IsKatoPB (lbmGMC d γ (h ω)) ∧
      (∀ R : ℝ, 0 < R → (∃ C : ℝ≥0, ∀ x, greenPot R (lbmGMC d γ (h ω)) x ≤ C) ∧
        Continuous fun x => (greenPot R (lbmGMC d γ (h ω)) x).toReal) ∧
      IsStrictPCAF (pcafClock (lbmGMC d γ (h ω))) ∧
      HasGreenMartingale (pcafClock (lbmGMC d γ (h ω))) (lbmGMC d γ (h ω)) ∧
      ∀ A : BrownianPath d → ℝ≥0 → ℝ≥0∞, IsStrictPCAF A → HasGreenMartingale A (lbmGMC d γ (h ω)) →
        ∀ x, ∀ᵐ b ∂(bm x), ∀ t, A b t = pcafClock (lbmGMC d γ (h ω)) b t :=
  by exact LBMHigherDim.lbm_a1' LBMHigherDim.lbmAsmInputs hγ hh

end LBMHigherDim
