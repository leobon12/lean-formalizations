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
import SmallParameterAllDim.Frozen.F.Defs.SegPairing

/-!
# Frozen definition `SmallParameterAllDim.qFace` (packet FREEZE-FG)

F: source/first-order-every-dimension-2026-10-26.pdf, F p. 20, Corollary 8.2 (q_d).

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

/-- `q_d = med min_{y ∈ [0,1]^{d-1}} ⟨h, μ_[(0,y),(1,y)]⟩` (F p. 20, Corollary 8.2), the lower median under the
pinned law; the segment from `(0, y)` to `(1, y)` is the segment from `x ∈ face 0` to `x + e₁`. Convention source:
[2] §7, (7.1) (l. 643–645: `H(s,t) = ⟨h, μ_[(0,s),(1,t)]⟩`, `M_d = min_{y ∈ Y} H(y, y)`, `q_d = med M_d`); at `d = 2`
the planar predecessor's `q = med min_y ∫₀¹ h(x+iy) dx` (`source/planar-first-order-2026-09-30.pdf`, (1.6); its
Lean form `GaussianLQG.qConst` takes the minimum over a dyadic set, and the identification with `qFace 2` is not
proved here). The infimum ranges over the continuous version of the pairing by `segPairing_spec`. -/
def qFace (d : ℕ) : ℝ :=
  LQGMetric.lowerMedian (normLGFLaw d) (fun g => ⨅ x : cubeFace d 0, segPairing g (x : Rd d) (x + e₁ d))

end SmallParameterAllDim
