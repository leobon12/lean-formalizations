import GMCTilings.Spec.Anchors

/-!
# Provider of the frozen theorem `measurable_pppLaw_apply`

Implementation module of the theorem anchor `GMCTilings/Frozen/MeasurablePppLawApply.lean` (packet GST-FROZEN). It declares
`GMCTilings.measurable_pppLaw_apply_impl` with the frozen statement verbatim (copied from `GMCTilings/Prototype/Statement.lean` by
`planning/tools/gen_frozen.py`), proved by `GMCTilings.measurable_pppLaw_apply_proof` (`GMCTilings.Spec.Anchors`, GST-SPEC (GST-W5)). It imports library modules only, never the anchor.
Sealing (orchestrator): the anchor's body becomes `by exact GMCTilings.measurable_pppLaw_apply_impl`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
variable {d : ℕ}

/-- `M ↦ pppLaw M` is a kernel on σ-finite intensities, in the sense needed by `IsCoxGiven`. -/
theorem measurable_pppLaw_apply_impl {X : Type*} [MeasurableSpace X] {B : Set (Config X)} (hB : MeasurableSet B)
    {F : Type*} [MeasurableSpace F] {I : F → Measure X} (hI : Measurable I) (hσ : ∀ f, SigmaFinite (I f)) :
    Measurable fun f => pppLaw (I f) B :=
  by apply GMCTilings.measurable_pppLaw_apply_proof <;> assumption

end GMCTilings
