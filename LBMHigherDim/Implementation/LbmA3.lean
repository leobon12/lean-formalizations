import LBMHigherDim.LBM.Final

/-!
# Provider of the frozen theorem `lbm_a3`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/LbmA3.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.lbm_a3_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/TierA.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.lbm_a3' LBMHigherDim.lbmAsmInputs` (`LBMHigherDim.LBM.Final`, LBM-ASM, LBM-ASM2 (L46, L48, L51; `lbmAsmInputs`, `LBM/Final.lean`)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.lbm_a3_impl` applied to the explicit binder names.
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

/-- **(a3)** Approximation, deterministic in the approximating sequence (L0#11): continuous densities `ϱ_k ≥ 0` with
`ϱ_k dy → µ` vaguely and uniform Kato control give `sup_{x ∈ B(0,R)} E_x sup_{t ≤ τ_R} |∫₀ᵗ ϱ_k(B_s) ds − F_t|² → 0` and
convergence in `P_x`-probability, uniformly on `[0,T]`, from every start. -/
theorem lbm_a3_impl (hγ : Subcritical d γ) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, ∀ ϱs : ℕ → Euc d → ℝ, (∀ k, Continuous (ϱs k)) → (∀ k y, 0 ≤ ϱs k y) →
      IsVagueLimitSeq (fun k => volume.withDensity fun y => ENNReal.ofReal (ϱs k y)) (lbmGMC d γ (h ω)) →
      HasUniformKato (fun k => volume.withDensity fun y => ENNReal.ofReal (ϱs k y)) →
      (∀ R : ℝ, 0 < R → Tendsto (fun k => ⨆ x ∈ Metric.ball (0 : Euc d) R,
          ∫⁻ b, clockGap (ϱs k) (pcafClock (lbmGMC d γ (h ω))) (exitBall R b) b ^ 2 ∂(bm x)) atTop (𝓝 0)) ∧
      ∀ (x : Euc d) (T : ℝ≥0) (η : ℝ), 0 < η → Tendsto (fun k => bm x
          {b | ENNReal.ofReal η ≤ clockGap (ϱs k) (pcafClock (lbmGMC d γ (h ω))) T b}) atTop (𝓝 0) :=
  by exact LBMHigherDim.lbm_a3' LBMHigherDim.lbmAsmInputs hγ hh

end LBMHigherDim
