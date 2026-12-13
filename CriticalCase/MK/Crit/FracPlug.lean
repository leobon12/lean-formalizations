import CriticalCase.MK.Crit.FixedSide
import CriticalCase.MK.Crit.TreePlug
import CriticalCase.MK.Crit.GreenPlug
import CriticalCase.Chaos.BarrierPlug

/-!
# TT-2, unconditional

The TT-2 plan headline `lintegral_cubeExcess_rpow_le_frac` ((7.6) with the Weyl factor for every cube of every fixed side,
`#fixed-side-cubes`) and MK-A's adapter `fracHalfAt_crit`, from the conditional theorems of P-MK-TT-2 with the landed
headlines of KTH-1 (`lintegral_treeHtInfM_rpow_le`, PLUG-4), BAR (`prob_barrier_compl_le`, PLUG-2) and GS
(`tsum_lintegral_killed_le`, PLUG-2). The terms are the ones rehearsed in `planning/drafts/P-MK-TT-2/PlugIn.lean`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.MK.Crit

open MinkowskiContent HigherDimLQGMetric
open MinkowskiContent.Endgame (cube tripleCube)
open MinkowskiContent.Filtration (height alive)
open MinkowskiContent.Field (fieldX)

variable {d : ℕ}

/-- TT-2 headline: (7.6) with the Weyl factor for every cube of every fixed side `ℓ > 0` (`#fixed-side-cubes`, A10). -/
theorem lintegral_cubeExcess_rpow_le_frac [NeZero d] (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
    (hξ : 0 < ξ) {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ γ D) :
    ∃ rb : ℝ, γ / ξ < rb ∧ ∀ r p : ℝ, γ / ξ < r → r < rb → 0 < p → p < (γ / ξ) / r →
      ∀ (a : Fin d → ℝ) (ℓ : ℝ), 0 < ℓ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
        ∀ (g : C(Rd d, ℝ)) (L : ℝ), 0 ≤ L → (∀ x ∈ tripleCube a ℓ, |g x| ≤ L) → ∀ ε : ℝ, 0 < ε →
          ∫⁻ ω, Scale.cubeExcess (D (addFun (fieldX P W ω) g)) ε a ℓ ^ p ∂P ≤
            ENNReal.ofReal (C * Real.exp (C * L) * min (ε ^ (-(p * (γ / ξ)))) (ε ^ (-(p * r)))) :=
  lintegral_cubeExcess_rpow_le_frac_of lintegral_treeHtInfM_rpow_le CriticalCase.Chaos.prob_barrier_compl_le
    tsum_lintegral_killed_le hd hγ hγd hξ hD

/-- TT-2 adapter: MK-A's I5. -/
theorem fracHalfAt_crit [NeZero d] (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ γ D) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) : FracHalfAt P W D :=
  fracHalfAt_crit_of lintegral_treeHtInfM_rpow_le CriticalCase.Chaos.prob_barrier_compl_le
    tsum_lintegral_killed_le hd hγ hγd hξ hD hW

end CriticalCase.MK.Crit
