import LBMHigherDim.LBM.Final

/-!
# Provider of the frozen theorem `lbm_a6`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/LbmA6.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.lbm_a6_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/TierA.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.lbm_a6' LBMHigherDim.lbmAsmInputs` (`LBMHigherDim.LBM.Final`, LBM-ASM, LBM-ASM2 (L46, L48, L51; `lbmAsmInputs`, `LBM/Final.lean`)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.lbm_a6_impl` applied to the explicit binder names.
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

/-- **(a6)** The mollifier clock (2.5), annealed (type (Q3)): uniformly in `x ∈ B(0,R)` up to `τ_R`, and on `[0,T]` from
every fixed `x`, as `ε ↓ 0` through all reals. -/
theorem lbm_a6_impl (hγ : Subcritical d γ) (hh : IsNormalizedLGF h P) :
    (∀ R η : ℝ, 0 < R → 0 < η → Tendsto (fun ε => ⨆ x ∈ Metric.ball (0 : Euc d) R, (P.prod (bm x))
        {q | ENNReal.ofReal η < clockGap (mollDensity (GMCTilings.alpha d γ) ε (h q.1))
          (pcafClock (lbmGMC d γ (h q.1))) (exitBall R q.2) q.2}) (𝓝[>] 0) (𝓝 0)) ∧
    ∀ (x : Euc d) (T : ℝ≥0) (η : ℝ), 0 < η → Tendsto (fun ε => (P.prod (bm x))
        {q | ENNReal.ofReal η < clockGap (mollDensity (GMCTilings.alpha d γ) ε (h q.1))
          (pcafClock (lbmGMC d γ (h q.1))) T q.2}) (𝓝[>] 0) (𝓝 0) :=
  by exact LBMHigherDim.lbm_a6' LBMHigherDim.lbmAsmInputs hγ hh

end LBMHigherDim
