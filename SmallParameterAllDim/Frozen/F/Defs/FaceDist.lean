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
import SmallParameterAllDim.Frozen.F.Defs.CubeFace

/-!
# Frozen definition `SmallParameterAllDim.faceDist` (packet FREEZE-FG)

F: source/first-order-every-dimension-2026-10-26.pdf, F p. 20, Corollary 8.2; F p. 3.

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

/-- The **unrestricted** distance between the opposite faces `{x₁ = 0}` and `{x₁ = 1}` of the unit cube
(F p. 20, Corollary 8.2; F p. 3: "All point and set distances in this paper are unrestricted whole-space
distances"): `inf_{x ∈ face 0, y ∈ face 1} F(x, y)`. This is [2]'s `C_ξ = inf_{s,t ∈ Y} D((0,s),(1,t))`
([2] §7, l. 633–636: "All distances remain unrestricted distances in ℝ^d"), and, at `d = 2`, the planar
predecessor's `C_γ = inf_{s,t ∈ [0,1]} D(is, 1+it)` with "No path restriction" (`source/planar-first-order-2026-09-30.pdf`,
(1.4); `.txt` l. 55–58). -/
def faceDist (d : ℕ) (F : C(Rd d × Rd d, ℝ)) : ℝ :=
  ⨅ x : cubeFace d 0, ⨅ y : cubeFace d 1, F ((x : Rd d), (y : Rd d))

end SmallParameterAllDim
