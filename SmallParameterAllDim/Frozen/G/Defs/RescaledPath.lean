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
# Frozen definition `SmallParameterAllDim.STG.rescaledPath` (packet FREEZE-FG)

G: source/transverse-geodesics-every-dimension-2026-10-26.pdf, G (1.12), p. 4 l. 190-194 (X_xi).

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

/-- `X(t) = (η(t) − t e₁)/s` — G (1.12) (p. 4, l. 190–194) with `s = ξ^{2/3}`, a continuous path `[0,1] → ℝ^d`.
Port of `SmallGammaGeodesics.rescaledPath`. -/
def rescaledPath (d : ℕ) (s : ℝ) (η : C(unitInterval, Rd d)) : C(unitInterval, Rd d) :=
  ⟨fun t => s⁻¹ • (η t - (t : ℝ) • e₁ d), by fun_prop⟩

end SmallParameterAllDim.STG
