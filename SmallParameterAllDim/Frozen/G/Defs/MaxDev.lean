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

/-!
# Frozen definition `SmallParameterAllDim.STG.maxDev` (packet FREEZE-FG)

G: source/transverse-geodesics-every-dimension-2026-10-26.pdf, G p. 3, Theorem A, l. 144-146 (M_xi).

Whole-file definition anchor (state SEALED in `SmallParameterAllDim/Frozen/frozen-anchors.json`; author approval
by delegation, ruling D16 of `planning/RULINGS.md`). The declaration (docstring and body) is the approved text
of `planning/drafts/ST-G-R/Defs.lean`, byte for byte; only the imports are new. Text changes listed by the
rulings: none. Any byte change of this file fails the frozen-anchor guard
(`planning/tools/check_frozen_anchors_sp.py`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace

namespace SmallParameterAllDim.STG

open HigherDimLFPP (Rd e₁)
open HigherDimLQGMetric

/-- `M(η) = max_{t ∈ [0,1]} dist(η(t), [0, e₁])` — G p. 3 (Theorem A, l. 144–146): `M_ξ = max_{z ∈ P_ξ} dist(z, [0,e₁])`
with `P_ξ` the image of the geodesic; for a path `η` with image `P_ξ` the maximum over the image is the supremum over
`t`. The supremum of a continuous function on the compact `[0,1]` is attained (no junk value). Port of
`SmallGammaGeodesics.maxDev` (ℂ, segment `[0,1]`) to `ℝ^d`. -/
def maxDev (d : ℕ) (η : C(unitInterval, Rd d)) : ℝ :=
  ⨆ t : unitInterval, Metric.infDist (η t) (segment ℝ (0 : Rd d) (e₁ d))

end SmallParameterAllDim.STG
