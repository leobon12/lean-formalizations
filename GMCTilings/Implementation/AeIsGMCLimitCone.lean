import GMCTilings.Spec.Held

/-!
# Provider of the frozen theorem `ae_isGMCLimit_cone`

Implementation module of the theorem anchor `GMCTilings/Frozen/AeIsGMCLimitCone.lean` (packet GST-FROZEN). It declares
`GMCTilings.ae_isGMCLimit_cone_impl` with the frozen statement verbatim (copied from `GMCTilings/Prototype/Statement.lean` by
`planning/tools/gen_frozen.py`), proved by `GMCTilings.ae_isGMCLimit_cone_proof` (`GMCTilings.Spec.Held`, GST-SPEC (GST-W4)). It imports library modules only, never the anchor.
Sealing (orchestrator): the anchor's body becomes `by exact GMCTilings.ae_isGMCLimit_cone_impl`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
variable {d : ℕ}

/-- Ruling G8 and Lemma 4.C, on the cone: the limits defining `M_h`, `ν_h` exist almost surely. -/
theorem ae_isGMCLimit_cone_impl {d : ℕ} {γ : ℝ} (hγ : InRange d γ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistRd d} (H : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) :
    ∀ᵐ ω ∂P, IsGMCLimit γ (h ω) (gmc γ (h ω)) ∧ IsGMCLimit (alpha d γ) (h ω) (gmc (alpha d γ) (h ω)) :=
  by apply GMCTilings.ae_isGMCLimit_cone_proof <;> assumption

end GMCTilings
