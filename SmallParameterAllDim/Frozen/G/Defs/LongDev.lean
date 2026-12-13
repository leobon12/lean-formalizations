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
import SmallParameterAllDim.Frozen.G.Defs.RescaledPath

/-!
# Frozen definition `SmallParameterAllDim.STG.longDev` (packet FREEZE-FG)

G: source/transverse-geodesics-every-dimension-2026-10-26.pdf, G (1.13), p. 4 l. 196-198.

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

/-- `sup_{t ∈ [0,1]} |X_1(t)|`, the longitudinal (first-coordinate) part of `X = rescaledPath d s η` — G (1.13)
(p. 4, l. 196–198). The first coordinate of `x ∈ ℝ^d` is written `⟪x, e₁⟫` (`inner_e₁_eq_coord`). Port of
`SmallGammaGeodesics.horizDev`. -/
def longDev (d : ℕ) (s : ℝ) (η : C(unitInterval, Rd d)) : ℝ :=
  ⨆ t : unitInterval, |inner ℝ (rescaledPath d s η t) (e₁ d)|

end SmallParameterAllDim.STG
