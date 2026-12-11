import GMCTilings.Spec.Held

/-!
# Provider of the frozen theorem `exists_isCoxGiven`

Implementation module of the theorem anchor `GMCTilings/Frozen/ExistsIsCoxGiven.lean` (packet GST-FROZEN). It declares
`GMCTilings.exists_isCoxGiven_impl` with the frozen statement verbatim (copied from `GMCTilings/Prototype/Statement.lean` by
`planning/tools/gen_frozen.py`), proved by `GMCTilings.exists_isCoxGiven_proof` (`GMCTilings.Spec.Held`, GST-SPEC (GST-W4, GST-W5)). It imports library modules only, never the anchor.
Sealing (orchestrator): the anchor's body becomes `by exact GMCTilings.exists_isCoxGiven_impl`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
variable {d : ℕ}

/-- Non-vacuity of the hypotheses of `Theorem11Statement`: a cone with a family of Cox processes, for all `ε > 0` at once (Poisson rain:
`pts ε` keeps the points of height at most `ε⁻¹` of one Poisson process on `ℝ^d × [0,∞)` with intensity `M_h ⊗ dt`). -/
theorem exists_isCoxGiven_impl (hd : 3 ≤ d) {α κ γ : ℝ} (hκ : 0 < κ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (h : Ω → DistRd d)
      (pts : ℝ → Ω → Config (Euc d)), IsAlphaQuantumCone d α κ h P ∧
        ∀ ε, 0 < ε → IsCoxGiven h (pts ε) (poissonIntensity γ ε) P :=
  by apply GMCTilings.exists_isCoxGiven_proof <;> assumption

end GMCTilings
