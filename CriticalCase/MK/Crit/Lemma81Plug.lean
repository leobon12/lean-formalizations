import CriticalCase.MK.Crit.Lemma81Side
import CriticalCase.MK.Crit.BToll
import CriticalCase.MK.Crit.FracPlug

/-!
# L81 and P92C, unconditional

The L81 plan headline `lemma81_crit` (Lemma 8.1 at δ = 0 for congruent cubes of every common side, Weyl factor) and the P92C plan
headline `bTollStatement_crit` (B-TOLL at δ = 0 for `m = 2`), from `lemma81_crit_of` (P-MK-L81) and `bTollStatement_crit_of`
(P-MK-P92C) with TT-2's landed headline `lintegral_cubeExcess_rpow_le_frac` (PLUG-11). The terms are the ones rehearsed in
`planning/drafts/P-MK-L81/PlugIn.lean` and `planning/reports/P-MK-P92C.md`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.MK.Crit

open MinkowskiContent HigherDimLQGMetric
open MinkowskiContent.Endgame (cube tripleCube)
open MinkowskiContent.Field (fieldX)

variable {d : ℕ}

/-- L81 headline: Lemma 8.1 at δ = 0 for congruent cubes of every common side (A9), Weyl factor. -/
theorem lemma81_crit [NeZero d] (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ γ D) :
    ∃ R₀ lam : ℝ, 1 < R₀ ∧ γ / ξ < lam ∧ ∀ R : ℝ, 1 < R → R ≤ R₀ → ∀ (a a' : Fin d → ℝ) (s : ℝ), 0 < s →
      Disjoint (interior (cube a s)) (interior (cube a' s)) → ∃ C : ℝ, 0 ≤ C ∧
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
        ∀ (g : C(Rd d, ℝ)) (L : ℝ), 0 ≤ L → (∀ x ∈ tripleCube a s ∪ tripleCube a' s, |g x| ≤ L) → ∀ ε : ℝ, 0 < ε →
          ∫⁻ ω, min (Scale.cubeExcess (D (addFun (fieldX P W ω) g)) ε a s)
              (Scale.cubeExcess (D (addFun (fieldX P W ω) g)) ε a' s) ^ R ∂P ≤
            ENNReal.ofReal (C * Real.exp (C * L) * min (ε ^ (-(R * (γ / ξ)))) (ε ^ (-(R * lam)))) :=
  lemma81_crit_of lintegral_cubeExcess_rpow_le_frac hd hγ hγd hξ hD

/-- P92C: B-TOLL at δ = 0 for `m = 2` (MK-A's `hToll`, metric premise at `Q = γ`). -/
theorem bTollStatement_crit [NeZero d] (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ γ D) : Cube.BTollStatement d ξ γ D 2 :=
  bTollStatement_crit_of lintegral_cubeExcess_rpow_le_frac lemma81_crit hd hγ hγd hξ hD

end CriticalCase.MK.Crit
