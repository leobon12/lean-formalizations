import GMCTilings.Spec.Anchors

/-!
# Provider of the frozen theorem `aemeasurable_radialPath_normLGFLaw`

Implementation module of the theorem anchor `GMCTilings/Frozen/AemeasurableRadialPathNormLGFLaw.lean` (packet GST-FROZEN). It declares
`GMCTilings.aemeasurable_radialPath_normLGFLaw_impl` with the frozen statement verbatim (copied from `GMCTilings/Prototype/Statement.lean` by
`planning/tools/gen_frozen.py`), proved by `GMCTilings.aemeasurable_radialPath_normLGFLaw_proof` (`GMCTilings.Spec.Anchors`, GST-SPEC (GST-W2)). It imports library modules only, never the anchor.
Sealing (orchestrator): the anchor's body becomes `by exact GMCTilings.aemeasurable_radialPath_normLGFLaw_impl`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
variable {d : ℕ}

/-- G1 (GST-SA SA#01, in place of the former anchor 3; proposed there as `aemeasurable_radialPath`, a name already taken by
`Field/RadialLaw.lean`): the radial path of the normalized LGF is a.e. measurable, so `lgfRadialLaw d` is a genuine push-forward
(ARCH §3.6; T2C.2(a)). -/
theorem aemeasurable_radialPath_normLGFLaw_impl (hd : 3 ≤ d) : AEMeasurable (radialPath (d := d)) (normLGFLaw d) :=
  by apply GMCTilings.aemeasurable_radialPath_normLGFLaw_proof <;> assumption

end GMCTilings
