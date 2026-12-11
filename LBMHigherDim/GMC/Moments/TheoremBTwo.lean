import LBMHigherDim.GMC.Moments.NEG
import LBMHigherDim.Spectral.Estimates.TheoremB

/-!
# Corollary L1B.11: Theorem B for `d = 2` (blueprint L1B, Corollary L1B.11)

`theoremB_two`: for `d = 2`, every subcritical `γ` and `β < Q`, a.s. the conclusion of Theorem B (SPEC2's
`theoremB_of_inputs`): in particular `m_{h̄,α,0}(x) = ∞` for every `x`, `m_{h̄,α,χ}(0) < ∞` for every `χ > 0` and
`d_{h̄,α}(0) = specDim 2 γ β` (`= 2`). Its inputs: `negStatement` (Theorem L1B.10, this packet), Lemma 5.18 (vacuous for
`d = 2`), the `L¹` phase (`canonL1PhaseInput`, GMC1) and **Lemma L3.11** in the form `NEGStatement 2 γ →
SpecLargeTimeStatement 2 γ` (`hL311`; packet LBM-SPEC3's `specLargeTimeStatement_of_NEG hγ hγ.l1Phase`, not landed when
this was written). This is the blueprint's proof of Corollary L1B.11: "By Theorem L1B.10, hypothesis (NEG) of Lemma L3.11
holds; the proof of Theorem B (iv) then applies".
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

/-- Lemma 5.18 is void for `d = 2`. -/
theorem specLowerBoundStatement_two (γ : ℝ) : SpecLowerBoundStatement 2 γ := fun h3 => absurd h3 (by norm_num)

variable {γ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd 2}

/-- **Corollary L1B.11 (Theorem B for `d = 2`)** (blueprint L1B): from Theorem L1B.10 (`negStatement`) and Lemma L3.11
(`hL311`: (NEG) ⟹ `J < ∞` a.s.). -/
theorem theoremB_two (hγ : Subcritical 2 γ) (hL311 : NEGStatement 2 γ → SpecLargeTimeStatement 2 γ) {β : ℝ}
    (hβ : β < GMCTilings.coupling 2 γ) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P,
      (IsKatoPB (specGMC 2 γ β (h ω)) ∧ ∀ x, ∀ᵐ b ∂(bm x), StrictMono (pcafClock (specGMC 2 γ β (h ω)) b) ∧
        Tendsto (pcafClock (specGMC 2 γ β (h ω)) b) atTop (𝓝 ⊤)) ∧
      (∀ χ ∈ Set.Ico 0 ((((2 : ℕ) : ℝ) - 2) / (2 + GMCTilings.alpha 2 γ ^ 2 / 2 - GMCTilings.alpha 2 γ * β)),
        specMoment (specGMC 2 γ β (h ω)) χ 0 0 = ⊤) ∧
      (∀ x, specMoment (specGMC 2 γ β (h ω)) 0 x x = ⊤) ∧
      (∀ χ, (((2 : ℕ) : ℝ) - 2) / (2 + GMCTilings.alpha 2 γ ^ 2 / 2 - GMCTilings.alpha 2 γ * β) < χ →
        specMoment (specGMC 2 γ β (h ω)) χ 0 0 < ⊤) ∧
      HasSpecDim (specGMC 2 γ β (h ω)) 0 (specDim 2 γ β) :=
  theoremB_of_inputs hγ hβ hh hγ.l1Phase (specLowerBoundStatement_two γ) (hL311 (negStatement hγ))

end LBMHigherDim
