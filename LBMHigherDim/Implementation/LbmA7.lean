import LBMHigherDim.LBM.Final

/-!
# Provider of the frozen theorem `lbm_a7`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/LbmA7.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.lbm_a7_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/TierA.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.lbm_a7' LBMHigherDim.lbmAsmInputs` (`LBMHigherDim.LBM.Final`, LBM-ASM, LBM-ASM2 (L46, L48, L51; `lbmAsmInputs`, `LBM/Final.lean`)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.lbm_a7_impl` applied to the explicit binder names.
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

/-- **(a7)** The LBM: (i) path description from every start (`d ≥ 3`: transience); (ii) strong Markov for the filtration
`𝒢_t = 𝓕⁺_{C_t}` on the Brownian space (L0's form, ruling L19 (1)); (iii) Feller;
(iv) `µ`-symmetry; (v) strong Feller resolvent (Theorem L2.16, Proposition L2.17, Theorem L2.18). -/
theorem lbm_a7_impl (hγ : Subcritical d γ) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P,
      (∀ x, AEMeasurable (GMCTilings.lbmPath (lbmGMC d γ (h ω))) (bm x)) ∧
      (∀ x, ∀ᵐ b ∂(bm x), (GMCTilings.lbmPath (lbmGMC d γ (h ω)) b).path 0 = x ∧
        (∀ t, invClock (pcafClock (lbmGMC d γ (h ω))) b t ≠ ⊤ ∧
          (GMCTilings.lbmPath (lbmGMC d γ (h ω)) b).path t = b (invClock (pcafClock (lbmGMC d γ (h ω))) b t).toNNReal) ∧
        (3 ≤ d → Tendsto (fun t => ‖(GMCTilings.lbmPath (lbmGMC d γ (h ω)) b).path t‖) atTop atTop)) ∧
      HasStrongMarkovTC (lbmGMC d γ (h ω)) ∧
      IsFellerFamily (lbmLawFrom (lbmGMC d γ (h ω))) ∧
      IsSymmetricFamily (lbmLawFrom (lbmGMC d γ (h ω))) (lbmGMC d γ (h ω)) ∧
      HasStrongFellerResolvent (lbmLawFrom (lbmGMC d γ (h ω))) :=
  by exact LBMHigherDim.lbm_a7' LBMHigherDim.lbmAsmInputs hγ hh

end LBMHigherDim
