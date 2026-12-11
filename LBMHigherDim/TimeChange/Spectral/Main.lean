import LBMHigherDim.TimeChange.Spectral.GreenLBM
import LBMHigherDim.TimeChange.Spectral.Prop25

/-!
# Block TC, part b, assembled: Theorem L2A.11(b) and Proposition 2.5 with no named input

Lemma L2A.4 for the LBM (`hasGreenIdentity_tcKernel`) discharges `L2AGreenInput` (`l2aGreenInput`), so:
* `hasHeatKernel_lbmLawFrom'`: under Hypothesis L2A.1 (`IsTCMeasure ν`), `HasHeatKernel (lbmLawFrom ν) ν` — a Borel
  `p : ℝ × ℝ^d × ℝ^d → [0, ∞)` with `P_t(x, dy) = p(t, x, y) ν(dy)` for every `t > 0` and every `x` (Theorem L2A.11(b));
* `ae_hasHeatKernel'`, `lbm_a8_of'`, `theoremB_kernel_heat_of'`: Proposition 2.5 in the form of the prototypes `lbm_a8`
  and `theoremB_kernel` (first clause), for random measures satisfying Hypothesis L2A.1 almost surely.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory

namespace LBMHigherDim.Spectral

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric

variable {d : ℕ}

/-- Lemma L2A.4 for every measure satisfying Hypothesis L2A.1: the named input is proved. -/
theorem l2aGreenInput (hd : 2 ≤ d) : L2AGreenInput d := fun ν hν => by
  have := hν.1.1
  exact hasGreenIdentity_tcKernel hd hν

/-- **Theorem L2A.11(b)** (deterministic form of Proposition 2.5), with no named input. -/
theorem hasHeatKernel_lbmLawFrom' (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsTCMeasure ν) :
    HasHeatKernel (lbmLawFrom ν) ν :=
  hasHeatKernel_lbmLawFrom hd (l2aGreenInput hd) hν

/-- **Proposition 2.5** for a random measure satisfying Hypothesis L2A.1 almost surely. -/
theorem ae_hasHeatKernel' (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μs : Ω → Measure (Euc d)} (h : ∀ᵐ ω ∂P, IsTCMeasure (μs ω)) :
    ∀ᵐ ω ∂P, (∀ x, AEMeasurable (GMCTilings.lbmPath (μs ω)) (bm x)) ∧
      HasHeatKernel (lbmLawFrom (μs ω)) (μs ω) :=
  ae_hasHeatKernel hd (l2aGreenInput hd) h

/-- **`lbm_a8`** (its full conclusion) from Hypothesis L2A.1 for `lbmGMC d γ (h ω)` almost surely. -/
theorem lbm_a8_of' (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d} {γ : ℝ}
    (hT : ∀ᵐ ω ∂P, IsTCMeasure (lbmGMC d γ (h ω))) :
    ∀ᵐ ω ∂P, (∀ x, AEMeasurable (GMCTilings.lbmPath (lbmGMC d γ (h ω))) (bm x)) ∧
      HasHeatKernel (lbmLawFrom (lbmGMC d γ (h ω))) (lbmGMC d γ (h ω)) :=
  lbm_a8_of hd (l2aGreenInput hd) hT

/-- The first clause of **`theoremB_kernel`** from Hypothesis L2A.1 for `specGMC d γ β (h ω)` almost surely. -/
theorem theoremB_kernel_heat_of' (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}
    {γ β : ℝ} (hT : ∀ᵐ ω ∂P, IsTCMeasure (specGMC d γ β (h ω))) :
    ∀ᵐ ω ∂P, (∀ x, AEMeasurable (GMCTilings.lbmPath (specGMC d γ β (h ω))) (bm x)) ∧
      HasHeatKernel (lbmLawFrom (specGMC d γ β (h ω))) (specGMC d γ β (h ω)) :=
  theoremB_kernel_heat_of hd (l2aGreenInput hd) hT

end LBMHigherDim.Spectral
