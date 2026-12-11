import LBMHigherDim.Field.SphPath

/-!
# Provider of the frozen theorem `aemeasurable_sphPath`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/AemeasurableSphPath.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.aemeasurable_sphPath_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/Sphere.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.aemeasurable_sphPath'` (`LBMHigherDim.Field.SphPath`, LBM-FIELD (L36; amended L36)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.aemeasurable_sphPath_impl` applied to the explicit binder names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
variable {d : ℕ}

/-- `ω ↦ S^x(h ω)` is a.e.-measurable for every whole-space LGF and every centre (R2-L4#11 (iii)). -/
theorem aemeasurable_sphPath_impl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hd : 2 ≤ d) (hh : IsWholeSpaceLGF h P) (x : Rd d) : AEMeasurable (fun ω => sphPath (h ω) x) P :=
  by exact LBMHigherDim.aemeasurable_sphPath' hd hh x

end LBMHigherDim
