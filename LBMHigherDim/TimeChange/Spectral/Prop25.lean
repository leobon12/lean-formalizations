import LBMHigherDim.TimeChange.Spectral.Inputs
import LBMHigherDim.Prototype.TierA
import LBMHigherDim.Prototype.TierB

/-!
# Proposition 2.5 (every `d ≥ 2`, every `t > 0`; blueprint L2A) and the heat-kernel clauses of `lbm_a8`, `theoremB_kernel`

* `hasHeatKernel_lbmLawFrom`: Theorem L2A.11(b) for every `ν` satisfying Hypothesis L2A.1 (deterministic);
* `ae_hasHeatKernel`: for a random measure `ω ↦ µ_ω` that satisfies Hypothesis L2A.1 `P`-a.s., the conjunction stated by
  the prototypes `lbm_a8` (`µ_ω = lbmGMC d γ (h ω)`) and the first clause of `theoremB_kernel` (`µ_ω = specGMC d γ β (h ω)`):
  `P`-a.s., `lbmPath µ_ω` is `P_x`-a.e. measurable for every `x` (SV#01) and `HasHeatKernel (lbmLawFrom µ_ω) µ_ω`.
  The a.s. Hypothesis L2A.1 is Lemma 5.8 (local power ball bound with `a > d − 2`) and Theorem 5.12 (B3), (B4) (strict
  increase and divergence from every start), proved by other blocks.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory

namespace LBMHigherDim.Spectral

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric

variable {d : ℕ}

/-- **Theorem L2A.11(b)** (deterministic form of Proposition 2.5). -/
theorem hasHeatKernel_lbmLawFrom (hd : 2 ≤ d) (hG : L2AGreenInput d) {ν : Measure (Euc d)} (hν : IsTCMeasure ν) :
    HasHeatKernel (lbmLawFrom ν) ν :=
  hasHeatKernel_lbmLawFrom_of hd hν (hG ν hν)

/-- **Proposition 2.5** for a random measure satisfying Hypothesis L2A.1 almost surely, in the form of the prototypes
`lbm_a8` and `theoremB_kernel` (first clause). -/
theorem ae_hasHeatKernel (hd : 2 ≤ d) (hG : L2AGreenInput d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μs : Ω → Measure (Euc d)} (h : ∀ᵐ ω ∂P, IsTCMeasure (μs ω)) :
    ∀ᵐ ω ∂P, (∀ x, AEMeasurable (GMCTilings.lbmPath (μs ω)) (bm x)) ∧
      HasHeatKernel (lbmLawFrom (μs ω)) (μs ω) := by
  filter_upwards [h] with ω hω
  have := hω.1.1
  exact ⟨fun x => aemeasurable_lbmPath hd hω.1 hω.2 x, hasHeatKernel_lbmLawFrom hd hG hω⟩

/-- The heat-kernel clause of **`lbm_a8`**, from Hypothesis L2A.1 for `lbmGMC d γ (h ω)` almost surely. -/
theorem lbm_a8_of (hd : 2 ≤ d) (hG : L2AGreenInput d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DistRd d} {γ : ℝ} (hT : ∀ᵐ ω ∂P, IsTCMeasure (lbmGMC d γ (h ω))) :
    ∀ᵐ ω ∂P, (∀ x, AEMeasurable (GMCTilings.lbmPath (lbmGMC d γ (h ω))) (bm x)) ∧
      HasHeatKernel (lbmLawFrom (lbmGMC d γ (h ω))) (lbmGMC d γ (h ω)) :=
  ae_hasHeatKernel hd hG hT

/-- The first clause of **`theoremB_kernel`** (SA#01: such a heat kernel `p̄` exists), from Hypothesis L2A.1 for
`specGMC d γ β (h ω)` almost surely (Cor L3.9(b)). -/
theorem theoremB_kernel_heat_of (hd : 2 ≤ d) (hG : L2AGreenInput d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DistRd d} {γ β : ℝ} (hT : ∀ᵐ ω ∂P, IsTCMeasure (specGMC d γ β (h ω))) :
    ∀ᵐ ω ∂P, (∀ x, AEMeasurable (GMCTilings.lbmPath (specGMC d γ β (h ω))) (bm x)) ∧
      HasHeatKernel (lbmLawFrom (specGMC d γ β (h ω))) (specGMC d γ β (h ω)) :=
  ae_hasHeatKernel hd hG hT

end LBMHigherDim.Spectral
