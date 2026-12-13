import HigherDimLQGMetric.Frozen.IsStrongExpMetric
import HigherDimLQGMetric.Frozen.IsNormalizedLGF
import HigherDimLQGMetric.Frozen.DistExp
import HigherDimLQGMetric.Frozen.NormLGFLaw
import HigherDimLQGMetric.Frozen.NormLGFLawSpec
import HigherDimLQGMetric.Frozen.BumpTest
import HigherDimLQGMetric.Frozen.UnitSphereProb
import HigherDimLQGContinuity.Frozen.SupDistLU
import HigherDimLQGContinuity.Frozen.IsMedianOne
import HigherDimLQGContinuity.Frozen.EuclidDistC
import HigherDimLFPP.Frozen.E1
import HigherDimLFPP.Upper.PolygonMeasure
import LQGMetric.Statement.LFPP
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Probability.Distributions.Gaussian.Real
import LQGMetric.Statement.Dimension

/-!
# Frozen definition `SmallParameterAllDim.cubeFace` (packet FREEZE-FG)

F: source/first-order-every-dimension-2026-10-26.pdf, F p. 20, Corollary 8.2 (face convention of [2] Section 7).

Whole-file definition anchor (state SEALED in `SmallParameterAllDim/Frozen/frozen-anchors.json`; author approval
by delegation, ruling D15 of `planning/RULINGS.md`). The declaration (docstring and body) is the approved text
of `planning/drafts/ST-F-R/Defs.lean`, byte for byte; only the imports are new. Text changes listed by the
rulings: none. Any byte change of this file fails the frozen-anchor guard
(`planning/tools/check_frozen_anchors_sp.py`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim

open MeasureTheory Filter Topology Set
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)

/-- The face `{x ∈ [0,1]^d : x₁ = a}` of the unit cube (`a = 0` or `1`; first coordinate = index `0`, the
coordinate of `e₁`), for Corollary 8.2 (F p. 20). Convention source: F p. 20 cites "the convention of [2, Section 7]";
[2] = `source/inputs/ref2-unified-first-order-exponential-metrics.txt` §7, l. 631–636: `Y = [0,1]^{d-1}`, the faces
are `{0} × Y` and `{1} × Y`. -/
def cubeFace (d : ℕ) (a : ℝ) : Set (Rd d) :=
  {x | (∀ i : Fin d, x i ∈ Icc (0 : ℝ) 1) ∧ ∀ i : Fin d, (i : ℕ) = 0 → x i = a}

end SmallParameterAllDim
