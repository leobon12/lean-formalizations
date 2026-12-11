import LBMHigherDim.LBM.Final

/-!
# Provider of the frozen theorem `lbm_a9`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/LbmA9.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.lbm_a9_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/TierA.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.lbm_a9' LBMHigherDim.lbmAsmInputs` (`LBMHigherDim.LBM.Final`, LBM-ASM, LBM-ASM2 (L46, L48, L51; `lbmAsmInputs`, `LBM/Final.lean`)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.lbm_a9_impl` applied to the explicit binder names.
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

/-- **(a9)** Coordinate change for `ϕ(y) = z + cUy` (type (Q3)): (i) the measure, with `Q_α`; (ii) the clock, with `Q`;
(iii) the LBM path (B–G (2.6), Propositions 3.10, 5.1, 5.2). -/
theorem lbm_a9_impl (hγ : Subcritical d γ) (hh : IsNormalizedLGF h P) (c : ℝ≥0) (hc : 0 < c) (U : Rd d ≃ₗᵢ[ℝ] Rd d)
    (z x : Euc d) :
    (∀ᵐ ω ∂P, ∀ A : Set (Euc d), MeasurableSet A →
      lbmGMC d γ (h ω) ((fun y => z + (c : ℝ) • U y) '' A) =
        canonGMC (GMCTilings.alpha d γ)
          (addConst (simComp c U z (h ω)) (gmcQ d (GMCTilings.alpha d γ) * Real.log c)) A ∧
      lbmGMC d γ (h ω) ((fun y => z + (c : ℝ) • U y) '' A) =
        ENNReal.ofReal ((c : ℝ) ^ ((d : ℝ) + GMCTilings.alpha d γ ^ 2 / 2) *
          Real.exp (GMCTilings.alpha d γ * sphereAvg (h ω) c z)) *
        lbmGMC d γ (addConst (simComp c U z (h ω)) (-sphereAvg (h ω) c z)) A) ∧
    (∀ᵐ q ∂(P.prod (bm x)), ∀ t : ℝ≥0,
      pcafClock (lbmGMC d γ (h q.1)) q.2 (c ^ 2 * t) =
        pcafClock (lbmGMC d γ (addConst (simComp c U z (h q.1)) (GMCTilings.coupling d γ * Real.log c)))
          (simPullPath c U z q.2) t ∧
      pcafClock (lbmGMC d γ (h q.1)) q.2 (c ^ 2 * t) =
        ENNReal.ofReal ((c : ℝ) ^ (GMCTilings.alpha d γ * GMCTilings.coupling d γ) *
          Real.exp (GMCTilings.alpha d γ * sphereAvg (h q.1) c z)) *
        pcafClock (lbmGMC d γ (addConst (simComp c U z (h q.1)) (-sphereAvg (h q.1) c z))) (simPullPath c U z q.2) t) ∧
    (∀ᵐ q ∂(P.prod (bm x)), ∀ t : ℝ≥0,
      (c : ℝ)⁻¹ • U.symm ((GMCTilings.lbmPath (lbmGMC d γ (h q.1)) q.2).path t - z) =
        (GMCTilings.lbmPath (lbmGMC d γ (addConst (simComp c U z (h q.1)) (GMCTilings.coupling d γ * Real.log c)))
          (simPullPath c U z q.2)).path t) :=
  by exact LBMHigherDim.lbm_a9' LBMHigherDim.lbmAsmInputs hγ hh c hc U z x

end LBMHigherDim
