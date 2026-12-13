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
import SmallParameterAllDim.Frozen.F.Defs.IsParam

/-!
# Frozen definition `SmallParameterAllDim.NV` (packet FREEZE-FG)

F: source/first-order-every-dimension-2026-10-26.pdf, the statement of nonvacuity at one d and one normalization (AUD-F3 M3).

Whole-file definition anchor (state SEALED in `SmallParameterAllDim/Frozen/frozen-anchors.json`; author approval
by delegation, ruling D15 of `planning/RULINGS.md`). The declaration (docstring and body) is the approved text
of `planning/drafts/AUD-F3/Probe.lean`, byte for byte; only the imports are new. Text changes listed by the
rulings: new per AUD-F3 M3 (verbatim from AUD-F3/Probe.lean; needed by indist_small). Any byte change of this file fails the frozen-anchor guard
(`planning/tools/check_frozen_anchors_sp.py`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim

open MeasureTheory Filter Topology Set Asymptotics
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)

/-- The statement of `nonvacuity` at one `d`, for one normalization (as a hypothesis). -/
def NV (d : ℕ) (N : (DistRd d → ContMetric d) → Prop) : Prop :=
  ∃ γ₁ : ℝ, 0 < γ₁ ∧ ∀ γ ∈ Ioo (0 : ℝ) γ₁, ∃ ξ : ℝ, IsParam d γ ξ ∧
    ∃ E : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) E ∧ N E

end SmallParameterAllDim
