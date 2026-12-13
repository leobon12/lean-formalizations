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
import SmallParameterAllDim.Frozen.G.Defs.AXi
import SmallParameterAllDim.Discharge.Batch4

/-!
# Provider of `SmallParameterAllDim.STG.exponent_bound` (reserved by packet FREEZE-FG)

Implementation module of the DRAFT_SORRY frozen anchor `SmallParameterAllDim.Frozen.G.ExponentBound` (`SmallParameterAllDim/Frozen/G/ExponentBound.lean`).
Reserved export: `SmallParameterAllDim.Provider.G.exponent_bound`, with exactly the anchor's statement. At freeze time this stub has no declaration; the
frozen anchor imports it (the guard requires it in the frozen prefix). It must never import the anchor module. While
the anchor is DRAFT_SORRY, no module other than the anchor may import this module (quarantine).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace SmallParameterAllDim.STG

open HigherDimLFPP (Rd e₁)
open HigherDimLQGMetric

/-- **Theorem B, (1.11)** (the distance exponent to second order). -/
theorem _root_.SmallParameterAllDim.Provider.G.exponent_bound :
    ∀ (d : ℕ), 2 ≤ d → ∃ C ξ₁ : ℝ, 0 < ξ₁ ∧ ∀ ξ ∈ Ioo (0 : ℝ) ξ₁,
      -C * ξ ^ 2 ≤ 1 - aXi d ξ ∧ 1 - aXi d ξ ≤ C * ξ ^ (4 / 3 : ℝ) :=
  SmallParameterAllDim.G.Assembly.exponent_bound SmallParameterAllDim.Discharge.prop72_all SmallParameterAllDim.Discharge.lemma74_all

end SmallParameterAllDim.STG
