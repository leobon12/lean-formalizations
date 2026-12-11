import LBMHigherDim.Field.SphPath

/-!
# Provider of the frozen theorem `ae_sphPath_zero_eq_radialPath`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/AeSphPathZeroEqRadialPath.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.ae_sphPath_zero_eq_radialPath_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/Sphere.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.ae_sphPath_zero_eq_radialPath'` (`LBMHigherDim.Field.SphPath`, LBM-FIELD (L36)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.ae_sphPath_zero_eq_radialPath_impl` applied to the explicit binder names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
variable {d : ℕ}

/-- The general-centre definition agrees with GMCTilings' frozen `radialPath` at `x = 0` for the normalized field (R2-L4#11). -/
theorem ae_sphPath_zero_eq_radialPath_impl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hh : IsNormalizedLGF h P) : ∀ᵐ ω ∂P, sphPath (h ω) 0 = GMCTilings.radialPath (h ω) :=
  by exact LBMHigherDim.ae_sphPath_zero_eq_radialPath' hh

end LBMHigherDim
