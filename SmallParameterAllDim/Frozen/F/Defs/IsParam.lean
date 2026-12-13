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
# Frozen definition `SmallParameterAllDim.IsParam` (packet FREEZE-FG)

F: source/first-order-every-dimension-2026-10-26.pdf, F p. 3, (1.7).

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

/-- **The parameter correspondence** (F p. 3, (1.7): `Q_d(ξ) = d/γ + γ/2`, `ξ = γ/d_γ`), one equation in every
dimension: `ξ > 0` and `Q_d(ξ) = d/γ + γ/2`, with `Q_d = distExp d` the LFPP distance exponent. For
`0 < γ < √(2d)` this `ξ` exists and is unique (`HigherDimLQGContinuity.distExp_eq_gammaQ_iff`: it is
`HigherDimLQGContinuity.xiOfGamma d γ`). For `d = 2` it is Gwynne–Miller's `ξ_γ = γ/d_γ` (`LQGMetric.xiGamma`,
`d_γ = 2/χ` the Ding–Gwynne dimension), the parameter of the planar LQG metric F uses in `d = 2` (F p. 2), by the
planar exponent identity `SmallParameterAllDim.distExp_two_xiGamma` (`SmallParameterAllDim/Bridge/DistExpTwo.lean`,
PR-DX2; `isParam_iff_caseSplit` in `Defs.lean`). For `d ≥ 3`, `d_γ` is not independently defined (INV IMPRECISE-2).
The metric is then a strong assignment at `(ξ, d/γ + γ/2)` in every dimension. -/
def IsParam (d : ℕ) (γ ξ : ℝ) : Prop :=
  0 < ξ ∧ distExp d ξ = (d : ℝ) / γ + γ / 2

end SmallParameterAllDim
