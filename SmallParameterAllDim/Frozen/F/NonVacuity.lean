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
import SmallParameterAllDim.Frozen.F.Defs.IsFaceMedianOne
import SmallParameterAllDim.Frozen.F.Defs.IsLowerMedianOne
import SmallParameterAllDim.Frozen.F.Defs.IsParam
import SmallParameterAllDim.Frozen.Provider.F.NonVacuity

/-!
# Frozen anchor `SmallParameterAllDim.nonvacuity` (packet FREEZE-FG)

F: source/first-order-every-dimension-2026-10-26.pdf, F p. 3 (1.7), Section 1.2; p. 20 (non-vacuity companion, AUD-F1 F3, AUD-F2 2(a)).

State DRAFT_SORRY (author approval by delegation, ruling D15 of `planning/RULINGS.md`). The statement
(docstring and declaration up to `:=`) is the approved text of `planning/drafts/ST-F-R/NonVacuity.lean`, byte for byte; only
the imports and the FROZEN_ANCHOR markers are new. Text changes listed by the rulings: none. The body between
the proof markers is exactly `by sorry`; a proof already found is kept in `planning/drafts/FREEZE-FG/proofs/`.
Quarantine: no module except this file may import this module, and none except this file and the provider may
import the provider, until the anchor is sealed.
Seal: prove the exact statement as `SmallParameterAllDim.Provider.F.nonvacuity` in the provider module
`SmallParameterAllDim.Frozen.Provider.F.NonVacuity` (never importing this module); then replace only the body by
`by exact SmallParameterAllDim.Provider.F.nonvacuity`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Non-vacuity of the hypotheses.** For `d ≥ 2` and all small `γ > 0` there is `ξ` with `IsParam d γ ξ`, a strong
assignment at `(ξ, d/γ + γ/2)` with point median one, and one with opposite-face median one. -/
theorem nonvacuity :
    ∀ d : ℕ, 2 ≤ d → ∃ γ₁ : ℝ, 0 < γ₁ ∧ ∀ γ ∈ Ioo (0 : ℝ) γ₁,
      ∃ ξ : ℝ, IsParam d γ ξ ∧
        (∃ E : DistRd d → ContMetric d,
          IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) E ∧ IsLowerMedianOne d E) ∧
        (∃ E : DistRd d → ContMetric d,
          IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) E ∧ IsFaceMedianOne d E) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SmallParameterAllDim.Provider.F.nonvacuity
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SmallParameterAllDim
-- FROZEN_ANCHOR_SUFFIX_END
