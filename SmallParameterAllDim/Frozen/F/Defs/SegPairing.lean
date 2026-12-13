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
# Frozen definition `SmallParameterAllDim.segPairing` (packet FREEZE-FG)

F: source/first-order-every-dimension-2026-10-26.pdf, F p. 2, (1.2)-(1.3); F (3.15); F Lemma 2.1 (p. 5) via segPairing_spec.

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

/-- **Segment pairing** `H(x, y) = ⟨h, μ_[x,y]⟩` (F p. 2, (1.2)–(1.3); F (3.15) for general endpoints):
the pairing of the field with the uniform probability measure `μ_[x,y] = ∫₀¹ δ_{(1-t)x+ty} dt` on the segment
(`HigherDimLFPP.Upper.segMeasure x y`, the image of Lebesgue measure on `[0,1]` under `t ↦ x + t(y - x)`).
F defines the pairing "by the `L²` limit of smooth pairings" (p. 2); here, as for the sphere average
`HigherDimLQGMetric.sphereAvg` and the planar `GaussianLQG.measPairing`, it is the limit of the pairings of the
field mollified by `bumpTest n` (scale `2^{-n}`), averaged over the segment. Where the limit does not exist,
`limUnder` returns an unspecified value (a null event for the LGF: F Lemma 2.1 / (2.2)); the companion target
`segPairing_spec` (F Lemma 2.1 for `bumpTest`) says that a.s. the limit exists at every pair of distinct endpoints
and `segLenPairing` is continuous, i.e. this is F's continuous version. `H_d = segPairing h 0 e₁`. -/
def segPairing {d : ℕ} (h : DistRd d) (x y : Rd d) : ℝ :=
  limUnder atTop fun n : ℕ => ∫ z, h (bumpTest n z) ∂(HigherDimLFPP.Upper.segMeasure x y)

end SmallParameterAllDim
