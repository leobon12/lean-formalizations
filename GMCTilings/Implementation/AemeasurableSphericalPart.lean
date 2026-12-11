import GMCTilings.Spec.Anchors

/-!
# Provider of the frozen theorem `aemeasurable_sphericalPart`

Implementation module of the theorem anchor `GMCTilings/Frozen/AemeasurableSphericalPart.lean` (packet GST-FROZEN). It declares
`GMCTilings.aemeasurable_sphericalPart_impl` with the frozen statement verbatim (copied from `GMCTilings/Prototype/Statement.lean` by
`planning/tools/gen_frozen.py`), proved by `GMCTilings.aemeasurable_sphericalPart_proof` (`GMCTilings.Spec.Anchors`, GST-SPEC (GST-W2)). It imports library modules only, never the anchor.
Sealing (orchestrator): the anchor's body becomes `by exact GMCTilings.aemeasurable_sphericalPart_impl`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
variable {d : ℕ}

/-- G2 (GST-SA SA#01): the spherical part of the normalized LGF is a.e. measurable, so `sphericalLaw d` is a genuine push-forward, and
`spherical_law` cannot hold through identical junk (ARCH §3.6). -/
theorem aemeasurable_sphericalPart_impl (hd : 3 ≤ d) : AEMeasurable (sphericalPart (d := d)) (normLGFLaw d) :=
  by apply GMCTilings.aemeasurable_sphericalPart_proof <;> assumption

end GMCTilings
