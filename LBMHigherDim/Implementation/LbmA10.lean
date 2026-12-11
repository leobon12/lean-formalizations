import LBMHigherDim.LBM.Final

/-!
# Provider of the frozen theorem `lbm_a10`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/LbmA10.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.lbm_a10_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/TierA.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.lbm_a10' LBMHigherDim.lbmAsmInputs` (`LBMHigherDim.LBM.Final`, LBM-ASM, LBM-ASM2 (L46, L48, L51; `lbmAsmInputs`, `LBM/Final.lean`)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.lbm_a10_impl` applied to the explicit binder names.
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

/-- **(a10)** The bridge clock (Theorem 5.15): for all `x, y` and `t > 0`, (D1) approximation under `P_{x,y,t}` for every
sequence as in (a3); (D2) uniform dyadic convergence on `[0,t]`, finite, continuous, strictly increasing clock; (D3)
continuity of `(x,y) ↦ E_{x,y,t}[Ψ(F|_{[0,t]})]`. -/
theorem lbm_a10_impl (hγ : Subcritical d γ) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, ∀ (t : ℝ≥0), 0 < t →
      (∀ (x y : Euc d) (ϱs : ℕ → Euc d → ℝ), (∀ k, Continuous (ϱs k)) → (∀ k z, 0 ≤ ϱs k z) →
        IsVagueLimitSeq (fun k => volume.withDensity fun z => ENNReal.ofReal (ϱs k z)) (lbmGMC d γ (h ω)) →
        HasUniformKato (fun k => volume.withDensity fun z => ENNReal.ofReal (ϱs k z)) →
        ∀ η : ℝ, 0 < η → Tendsto (fun k => bridge x y t
          {b | ENNReal.ofReal η ≤ clockGap (ϱs k) (pcafClock (lbmGMC d γ (h ω))) t b}) atTop (𝓝 0)) ∧
      (∀ x y : Euc d, ∀ᵐ b ∂(bridge x y t),
        (∃ F : ℝ≥0 → ℝ, TendstoUniformlyOn
          (fun (k : ℕ) s => GMCTilings.clockApprox (lbmGMC d γ (h ω)) ((1 / 2) ^ k) b s) F atTop (Set.Icc 0 t)) ∧
        (∀ s ≤ t, pcafClock (lbmGMC d γ (h ω)) b s ≠ ⊤) ∧
        ContinuousOn (pcafClock (lbmGMC d γ (h ω)) b) (Set.Icc 0 t) ∧
        StrictMonoOn (pcafClock (lbmGMC d γ (h ω)) b) (Set.Icc 0 t)) ∧
      ∀ Ψ : BoundedContinuousFunction C(Set.Icc (0 : ℝ≥0) t, ℝ) ℝ,
        Continuous fun xy : Euc d × Euc d => ∫ b, Ψ (clockOn (lbmGMC d γ (h ω)) t b) ∂(bridge xy.1 xy.2 t) :=
  by exact LBMHigherDim.lbm_a10' LBMHigherDim.lbmAsmInputs hγ hh

end LBMHigherDim
