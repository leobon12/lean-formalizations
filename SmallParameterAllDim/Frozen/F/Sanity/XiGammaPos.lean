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
import SmallParameterAllDim.Frozen.Provider.F.Sanity.XiGammaPos

/-!
# Frozen anchor `SmallParameterAllDim.xiGamma_pos` (packet FREEZE-FG)

F: source/first-order-every-dimension-2026-10-26.pdf, sanity lemma for IsParam (d = 2) (ST-F-R; AUD-F1 F6, AUD-F2).

State DRAFT_SORRY (author approval by delegation, ruling D15 of `planning/RULINGS.md`). The statement
(docstring and declaration up to `:=`) is the approved text of `planning/drafts/ST-F-R/Defs.lean (sanity lemmas)`, byte for byte; only
the imports and the FROZEN_ANCHOR markers are new. Text changes listed by the rulings: AUD-F3 M2: stale docstring replaced by AUD-F3's exact text. The body between
the proof markers is exactly `by sorry`; a proof already found is kept in `planning/drafts/FREEZE-FG/proofs/`.
Quarantine: no module except this file may import this module, and none except this file and the provider may
import the provider, until the anchor is sealed.
Seal: prove the exact statement as `SmallParameterAllDim.Provider.F.xiGamma_pos` in the provider module
`SmallParameterAllDim.Frozen.Provider.F.Sanity.XiGammaPos` (never importing this module); then replace only the body by
`by exact SmallParameterAllDim.Provider.F.xiGamma_pos`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim

open MeasureTheory Filter Topology Set
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- `ξ_γ = γ/d_γ > 0`: Gwynne–Miller's planar parameter is positive (with `distExp_two_xiGamma` this gives `IsParam 2 γ (xiGamma γ)` for `0 < γ < 2`). -/
theorem xiGamma_pos {γ : ℝ} (hγ : 0 < γ) : 0 < LQGMetric.xiGamma γ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SmallParameterAllDim.Provider.F.xiGamma_pos
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SmallParameterAllDim
-- FROZEN_ANCHOR_SUFFIX_END
