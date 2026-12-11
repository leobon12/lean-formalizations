import GMCTilings.Spec.Anchors

/-!
# Provider of the frozen theorem `aemeasurable_coneKernel`

Implementation module of the theorem anchor `GMCTilings/Frozen/AemeasurableConeKernel.lean` (packet GST-FROZEN). It declares
`GMCTilings.aemeasurable_coneKernel_impl` with the frozen statement verbatim (copied from `GMCTilings/Prototype/Statement.lean` by
`planning/tools/gen_frozen.py`), proved by `GMCTilings.aemeasurable_coneKernel_proof` (`GMCTilings.Spec.Anchors`, GST-SPEC (GST-W2)). It imports library modules only, never the anchor.
Sealing (orchestrator): the anchor's body becomes `by exact GMCTilings.aemeasurable_coneKernel_impl`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
variable {d : ℕ}

/-- G3 (GST-SA SA#01): the kernel `S ↦ (ν_S|_{(0,1]}).map (θ_· S)` of (2.2) is a.e. measurable, so the `bind` in `coneRadialLaw` is a
genuine mixture (T2C.2(a)). -/
theorem aemeasurable_coneKernel_impl (hd : 3 ≤ d) {κ : ℝ} (hκ : 0 < κ) :
    AEMeasurable (fun S : C(ℝ, ℝ) => ((recordMeasure κ S).restrict (Set.Ioc 0 1)).map fun t => pathShift t S)
      (lgfRadialLaw d) :=
  by apply GMCTilings.aemeasurable_coneKernel_proof <;> assumption

end GMCTilings
