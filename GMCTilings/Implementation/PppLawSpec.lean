import GMCTilings.Spec.Anchors

/-!
# Provider of the frozen theorem `pppLaw_spec`

Implementation module of the theorem anchor `GMCTilings/Frozen/PppLawSpec.lean` (packet GST-FROZEN). It declares
`GMCTilings.pppLaw_spec_impl` with the frozen statement verbatim (copied from `GMCTilings/Prototype/Statement.lean` by
`planning/tools/gen_frozen.py`), proved by `GMCTilings.pppLaw_spec_proof` (`GMCTilings.Spec.Anchors`, GST-SPEC (GST-W5)). It imports library modules only, never the anchor.
Sealing (orchestrator): the anchor's body becomes `by exact GMCTilings.pppLaw_spec_impl`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
variable {d : ℕ}

/-- `pppLaw` is the Poisson law, and the only one, for σ-finite intensity. -/
theorem pppLaw_spec_impl {X : Type*} [MeasurableSpace X] (M : Measure X) [SFinite M] [SigmaFinite M] :
    IsPoissonLaw M (pppLaw M) ∧ ∀ L, IsPoissonLaw M L → L = pppLaw M :=
  by apply GMCTilings.pppLaw_spec_proof <;> assumption

end GMCTilings
