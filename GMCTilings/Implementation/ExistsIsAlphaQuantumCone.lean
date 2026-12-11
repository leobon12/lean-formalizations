import GMCTilings.Spec.Anchors

/-!
# Provider of the frozen theorem `exists_isAlphaQuantumCone`

Implementation module of the theorem anchor `GMCTilings/Frozen/ExistsIsAlphaQuantumCone.lean` (packet GST-FROZEN). It declares
`GMCTilings.exists_isAlphaQuantumCone_impl` with the frozen statement verbatim (copied from `GMCTilings/Prototype/Statement.lean` by
`planning/tools/gen_frozen.py`), proved by `GMCTilings.exists_isAlphaQuantumCone_proof` (`GMCTilings.Spec.Anchors`, GST-SPEC (GST-W2)). It imports library modules only, never the anchor.
Sealing (orchestrator): the anchor's body becomes `by exact GMCTilings.exists_isAlphaQuantumCone_impl`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
variable {d : ℕ}

/-- Non-vacuity of the cone. -/
theorem exists_isAlphaQuantumCone_impl (hd : 3 ≤ d) {α κ : ℝ} (hκ : 0 < κ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (h : Ω → DistRd d),
      IsAlphaQuantumCone d α κ h P :=
  by apply GMCTilings.exists_isAlphaQuantumCone_proof <;> assumption

end GMCTilings
