import HigherDimLFPP.Frozen.E1
import HigherDimLQGMetric.Frozen.IsStrongExpMetric
import HigherDimLQGMetric.Frozen.IsNormalizedLGF
import HigherDimLQGMetric.Frozen.DistExp
import HigherDimLQGMetric.Select.GeodRel
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Order.LiminfLimsup
import SmallParameterAllDim.Frozen.G.Defs.MaxDev
import SmallParameterAllDim.Frozen.G.Defs.StraightPath

/-!
# Provider of `SmallParameterAllDim.STG.maxDev_straightPath` (reserved by packet FREEZE-FG)

Implementation module of the DRAFT_SORRY frozen anchor `SmallParameterAllDim.Frozen.G.Sanity.MaxDevStraightPath` (`SmallParameterAllDim/Frozen/G/Sanity/MaxDevStraightPath.lean`).
Reserved export: `SmallParameterAllDim.Provider.G.maxDev_straightPath`, with exactly the anchor's statement. At freeze time this stub has no declaration; the
frozen anchor imports it (the guard requires it in the frozen prefix). It must never import the anchor module. While
the anchor is DRAFT_SORRY, no module other than the anchor may import this module (quarantine).

Filled by SEAL-PREP-1 (2026-12-12): the declaration below is the anchor's prefix text (docstring and declaration up to `:=`) byte for byte, except that the declared name is replaced by the reserved export `SmallParameterAllDim.Provider.G.maxDev_straightPath` (written `_root_.…` inside the anchor's own namespace, so the statement elaborates in the anchor's exact `namespace`/`open` context); the only other change is to binder brackets before the type colon (the explicit data binder(s) `d` made implicit `{…}`), so that the guard's trivial seal body `by exact <export>` elaborates inside the anchor, where these binders are local hypotheses (PositiveQMetric precedent: its providers `upperExponent_finite`, `theorem12`). Types, binder names and order are unchanged; the simulated seal checks that the anchor's exact statement follows. Proof: the one kept by FREEZE-FG in `planning/drafts/FREEZE-FG/proofs/G-Defs-sanity.lean.txt`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace

namespace SmallParameterAllDim.STG

open HigherDimLFPP (Rd e₁)
open HigherDimLQGMetric

/-- The straight segment has height `0`. -/
theorem _root_.SmallParameterAllDim.Provider.G.maxDev_straightPath {d : ℕ} : maxDev d (straightPath d) = 0 := by
  have h : ∀ t : unitInterval, Metric.infDist ((t : ℝ) • e₁ d) (segment ℝ (0 : Rd d) (e₁ d)) = 0 := by
    intro t
    apply Metric.infDist_zero_of_mem
    rw [segment_eq_image_lineMap]
    refine ⟨t, ⟨t.2.1, t.2.2⟩, ?_⟩
    simp [AffineMap.lineMap_apply]
  simp only [maxDev, straightPath, ContinuousMap.coe_mk, h, ciSup_const]

end SmallParameterAllDim.STG
