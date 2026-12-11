import GMCTilings.Spec.Anchors

/-!
# Provider of the frozen theorem `tendsto_levelAverage`

Implementation module of the theorem anchor `GMCTilings/Frozen/TendstoLevelAverage.lean` (packet GST-FROZEN). It declares
`GMCTilings.tendsto_levelAverage_impl` with the frozen statement verbatim (copied from `GMCTilings/Prototype/Statement.lean` by
`planning/tools/gen_frozen.py`), proved by `GMCTilings.tendsto_levelAverage_proof` (`GMCTilings.Spec.Anchors`, GST-SPEC (GST-W2)). It imports library modules only, never the anchor.
Sealing (orchestrator): the anchor's body becomes `by exact GMCTilings.tendsto_levelAverage_impl`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
variable {d : ℕ}

/-- T2's (2.c), ruling G10: `coneRadialLaw` is the limit of the level averages of the first-passage laws, in total variation. -/
theorem tendsto_levelAverage_impl (hd : 3 ≤ d) {κ : ℝ} (hκ : 0 < κ) (T : ℝ) :
    Tendsto (fun b : ℝ => tvOn T
      ((ENNReal.ofReal b)⁻¹ • (volume.restrict (Set.Ioc 0 b)).bind (firstPassageLaw d κ)) (coneRadialLaw d κ))
      atTop (𝓝 0) :=
  by apply GMCTilings.tendsto_levelAverage_proof <;> assumption

end GMCTilings
