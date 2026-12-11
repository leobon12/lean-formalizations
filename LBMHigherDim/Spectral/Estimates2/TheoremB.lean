import LBMHigherDim.Spectral.Estimates2.Lower
import LBMHigherDim.Spectral.Estimates2.LargeTime
import LBMHigherDim.GMC.Moments.NEG

/-!
# Theorem B without named inputs (packet LBM-SPEC3)

SPEC2's `theoremB_of_inputs` with its two remaining inputs discharged:
* `specLowerBoundStatement` (Lemma 5.18, `d ≥ 3`): `specLowerBoundStatement_holds` (`Lower.lean`);
* `specLargeTimeStatement` (Lemma L3.11, its probabilistic part): `specLargeTimeStatement_of_NEG` (`LargeTime.lean`) with
  MOM3's `negStatement` (Theorem L1B.10);
and GMC1's `L¹` phase through `Subcritical.l1Phase`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ} {γ : ℝ}

/-- **Lemma 5.18** (blueprint L3, corrected; `d ≥ 3`) for every subcritical `γ`. -/
theorem specLowerBoundStatement (hγ : Subcritical d γ) : SpecLowerBoundStatement d γ :=
  specLowerBoundStatement_holds hγ hγ.l1Phase

/-- **Lemma L3.11, its probabilistic part** (blueprint L3, with (NEG) = Theorem L1B.10) for every subcritical `γ`. -/
theorem specLargeTimeStatement (hγ : Subcritical d γ) : SpecLargeTimeStatement d γ :=
  specLargeTimeStatement_of_NEG hγ hγ.l1Phase (negStatement hγ)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

/-- **Theorem B** (blueprint L3; the prototype `theoremB`, every `d ≥ 2`, every subcritical `γ`, every `β < Q`), with no
named input: SPEC2's `theoremB_of_inputs` with Lemma 5.18 and Lemma L3.11 proved. -/
theorem theoremB_unconditional (hγ : Subcritical d γ) {β : ℝ} (hβ : β < GMCTilings.coupling d γ)
    (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P,
      (IsKatoPB (specGMC d γ β (h ω)) ∧ ∀ x, ∀ᵐ b ∂(bm x), StrictMono (pcafClock (specGMC d γ β (h ω)) b) ∧
        Tendsto (pcafClock (specGMC d γ β (h ω)) b) atTop (𝓝 ⊤)) ∧
      (∀ χ ∈ Set.Ico 0 (((d : ℝ) - 2) / (2 + GMCTilings.alpha d γ ^ 2 / 2 - GMCTilings.alpha d γ * β)),
        specMoment (specGMC d γ β (h ω)) χ 0 0 = ⊤) ∧
      (∀ x, specMoment (specGMC d γ β (h ω)) 0 x x = ⊤) ∧
      (∀ χ, ((d : ℝ) - 2) / (2 + GMCTilings.alpha d γ ^ 2 / 2 - GMCTilings.alpha d γ * β) < χ →
        specMoment (specGMC d γ β (h ω)) χ 0 0 < ⊤) ∧
      HasSpecDim (specGMC d γ β (h ω)) 0 (specDim d γ β) :=
  theoremB_of_inputs hγ hβ hh hγ.l1Phase (specLowerBoundStatement hγ) (specLargeTimeStatement hγ)

end LBMHigherDim
