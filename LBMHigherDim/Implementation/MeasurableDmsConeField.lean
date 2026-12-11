import LBMHigherDim.Frozen.CopyRadialDist
import GMCTilings.Frozen.SphericalPart
import HigherDimLFPP.Frozen.Rd
import HigherDimLQGMetric.Frozen.DistOnMeasurableSpace
import HigherDimLQGMetric.Frozen.DistRd
import LBMHigherDim.Frozen.CopyConeMap
import GMCTilings.Cone.ConeLaw
import GMCTilings.Cone.RadialDist
import Mathlib

/-!
# Provider of the frozen theorem `measurable_dmsConeField`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/MeasurableDmsConeField.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.measurable_dmsConeField_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/DMS.lean` by `planning/tools/gen_frozen.py`), proved by the prototype's own proof, with `(Copy.measurable_coneMap (d := 2) β)` replaced by `(GMCTilings.Cone.measurable_coneMap (d := 2) β : Measurable (Copy.coneMap (d := 2) β))` (the replaced term names a theorem anchor, which no library module sees after the switch).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.measurable_dmsConeField_impl` applied to the explicit binder names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

/-- (SA#01) Certificate (L25): the sampling map of [DMS21]'s cone is measurable, so the last push-forward of `IsDMSQuantumCone` is
a genuine law. -/
theorem measurable_dmsConeField_impl (β : ℝ) {Ω' : Type*} [MeasurableSpace Ω'] {X : Ω' → C(ℝ, ℝ)} {g : Ω' → DistRd 2}
    (hX : Measurable X) (hg : Measurable g) :
    Measurable fun w => Copy.radialDist β (X w) + GMCTilings.sphericalPart (g w) := by
  have h1 : Measurable fun w => (X w, GMCTilings.sphericalPart (g w)) :=
    hX.prodMk (GMCTilings.Cone.measurable_sphericalPart.comp hg)
  have h2 := (GMCTilings.Cone.measurable_coneMap (d := 2) β : Measurable (Copy.coneMap (d := 2) β)).comp h1
  exact h2

end LBMHigherDim
