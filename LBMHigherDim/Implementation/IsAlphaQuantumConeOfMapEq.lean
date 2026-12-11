import LBMHigherDim.DMS.Lateral.Anchors

/-!
# Provider of the frozen theorem `isAlphaQuantumCone_of_map_eq`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/IsAlphaQuantumConeOfMapEq.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.isAlphaQuantumCone_of_map_eq_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/DMS.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.isAlphaQuantumCone_of_map_eq'` (`LBMHigherDim.DMS.Lateral.Anchors`, LBM-DMS2 (L61)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.isAlphaQuantumCone_of_map_eq_impl` applied to the explicit binder names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
variable {d : ℕ}

/-- **Lemma L5B.20(e)** (law ⇒ predicate; every `d ≥ 2`): a measurable random distribution with the law of Definition 2.11's cone
satisfies `IsAlphaQuantumCone d β κ`. -/
theorem isAlphaQuantumCone_of_map_eq_impl (hd : 2 ≤ d) (β : ℝ) {κ : ℝ} (hκ : 0 < κ) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d} (hm : Measurable h)
    (hlaw : P.map h = ((GMCTilings.coneRadialLaw d κ).prod (GMCTilings.sphericalLaw d)).map (Copy.coneMap β)) :
    GMCTilings.IsAlphaQuantumCone d β κ h P :=
  by exact LBMHigherDim.isAlphaQuantumCone_of_map_eq' hd β hκ hm hlaw

end LBMHigherDim
