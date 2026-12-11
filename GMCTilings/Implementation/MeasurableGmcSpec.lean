import GMCTilings.Spec.Held

/-!
# Provider of the frozen theorem `measurable_gmc_spec`

Implementation module of the theorem anchor `GMCTilings/Frozen/MeasurableGmcSpec.lean` (packet GST-FROZEN). It declares
`GMCTilings.measurable_gmc_spec_impl` with the frozen statement verbatim (copied from `GMCTilings/Prototype/Statement.lean` by
`planning/tools/gen_frozen.py`), proved by `GMCTilings.measurable_gmc_spec_proof` (`GMCTilings.Spec.Held`, GST-SPEC (GST-W4)). It imports library modules only, never the anchor.
Sealing (orchestrator): the anchor's body becomes `by exact GMCTilings.measurable_gmc_spec_impl`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
variable {d : ℕ}

open HigherDimLFPP (Rd) in
/-- E2 (GST-SA SA#07; proposed there as `measurable_gmc`, a name already taken by `GMC/Vague.lean`, which proves this statement):
`h ↦ μ_{h,β}` is measurable (T1 Def 1.G, T3 Def 4.B), as the pin-down `IsCoxGiven.map_eq` and `exists_isCoxGiven` need. -/
theorem measurable_gmc_spec_impl (β : ℝ) : Measurable (gmc β : DistRd d → Measure (Rd d)) :=
  by apply GMCTilings.measurable_gmc_spec_proof <;> assumption

end GMCTilings
