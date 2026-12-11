import GMCTilings.Spec.Anchors

/-!
# Provider of the frozen theorem `tendsto_prokhorovDist_of_stopped`

Implementation module of the theorem anchor `GMCTilings/Frozen/TendstoProkhorovDistOfStopped.lean` (packet GST-FROZEN). It declares
`GMCTilings.tendsto_prokhorovDist_of_stopped_impl` with the frozen statement verbatim (copied from `GMCTilings/Prototype/Bridges.lean` by
`planning/tools/gen_frozen.py`), proved by `GMCTilings.tendsto_prokhorovDist_of_stopped_proof` (`GMCTilings.Spec.Anchors`, GST-SPEC (GST-W7)). It imports library modules only, never the anchor.
Sealing (orchestrator): the anchor's body becomes `by exact GMCTilings.tendsto_prokhorovDist_of_stopped_impl`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk
variable {d : ℕ}

/-- Bridge 5 of G9: from stopped laws to `C([0,∞), ℝ^d)`, using that the limit does not leave large balls in bounded time. -/
theorem tendsto_prokhorovDist_of_stopped_impl {L : ℕ → Measure (PathSpace d)} {X : Measure (PathSpace d)}
    [∀ n, IsProbabilityMeasure (L n)] [IsProbabilityMeasure X]
    (hstop : ∀ R : ℝ, 0 < R → Tendsto (fun n => PathSpace.prokhorovDist
      ((L n).map fun f => stoppedPath (Metric.ball 0 R) f.path) (X.map fun f => stoppedPath (Metric.ball 0 R) f.path)) atTop (𝓝 0))
    (hcons : ∀ (T : ℝ≥0) (η : ℝ), 0 < η → ∃ R : ℝ, 0 < R ∧
      X {f | ∃ t ≤ T, f.path t ∉ Metric.ball (0 : Euc d) R} ≤ ENNReal.ofReal η) :
    Tendsto (fun n => PathSpace.prokhorovDist (L n) X) atTop (𝓝 0) :=
  by apply GMCTilings.tendsto_prokhorovDist_of_stopped_proof <;> assumption

end GMCTilings
