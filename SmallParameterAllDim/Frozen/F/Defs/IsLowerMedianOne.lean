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
# Frozen definition `SmallParameterAllDim.IsLowerMedianOne` (packet FREEZE-FG)

F: source/first-order-every-dimension-2026-10-26.pdf, F p. 3, (1.7); p. 19.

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

/-- **Point-median normalization** (F p. 3, (1.7)): the lower median `med X = inf {t : P[X ≤ t] ≥ 1/2}`
(`LQGMetric.lowerMedian`) of the unit distance `E_h(0, e₁)` under the law `normLGFLaw d` of the LGF pinned by
`h_1(0) = 0` equals `1`. (`D^γ_h = ρ^ξ_h / m_ξ` has lower median one because a positive scale preserves the
lower median, F p. 19.) -/
def IsLowerMedianOne (d : ℕ) (E : DistRd d → ContMetric d) : Prop :=
  LQGMetric.lowerMedian (normLGFLaw d) (fun g => (E g).1 (0, e₁ d)) = 1

end SmallParameterAllDim
