import GMCTilings.Spec.Anchors

/-!
# Provider of the frozen theorem `IsAlphaQuantumCone.map_eq`

Implementation module of the theorem anchor `GMCTilings/Frozen/IsAlphaQuantumConeMapEq.lean` (packet GST-FROZEN). It declares
`GMCTilings.IsAlphaQuantumCone.map_eq_impl` with the frozen statement verbatim (copied from `GMCTilings/Prototype/Statement.lean` by
`planning/tools/gen_frozen.py`), proved by `GMCTilings.IsAlphaQuantumCone.map_eq_proof` (`GMCTilings.Spec.Anchors`, GST-SPEC (GST-W2)). It imports library modules only, never the anchor.
Sealing (orchestrator): the anchor's body becomes `by exact GMCTilings.IsAlphaQuantumCone.map_eq_impl`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
variable {d : ℕ}

/-- The cone predicate pins down one law on `DistRd d`. -/
theorem IsAlphaQuantumCone.map_eq_impl (hd : 3 ≤ d) {α κ : ℝ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {h : Ω → DistRd d} {h' : Ω' → DistRd d} (H : IsAlphaQuantumCone d α κ h P) (H' : IsAlphaQuantumCone d α κ h' P') :
    P.map h = P'.map h' :=
  by apply GMCTilings.IsAlphaQuantumCone.map_eq_proof <;> assumption

end GMCTilings
