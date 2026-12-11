import LBMHigherDim.Sphere.TwoDim

/-!
# Provider of the frozen theorem `sphPath_law_two`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/SphPathLawTwo.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.sphPath_law_two_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/TierC.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.sphPath_law_two'` (`LBMHigherDim.Sphere.TwoDim`, LBM-SPHERE (L45)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.sphPath_law_two_impl` applied to the explicit binder names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)
variable {d : ℕ}

/-- **LBM-A₂** (SA#04; L0 Prop LBM-A₂, Lemma L4.8(e)): for ANY whole-space LGF on `ℝ²` and ANY centre `x`, `S^x` is a standard
two-sided Brownian motion. Used by Theorem D at `z ≠ 0` for `d = 2` ((C1) applied to `S^z`). -/
theorem sphPath_law_two_impl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd 2}
    (hh : IsWholeSpaceLGF h P) (x : Rd 2) :
    AEMeasurable (fun ω => sphPath (h ω) x) P ∧ P.map (fun ω => sphPath (h ω) x) = Copy.twoSidedWienerLaw :=
  by exact LBMHigherDim.sphPath_law_two' hh x

end LBMHigherDim
