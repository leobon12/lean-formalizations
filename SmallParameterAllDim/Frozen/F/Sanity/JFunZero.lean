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
import SmallParameterAllDim.Frozen.F.Defs.JFun
import SmallParameterAllDim.Frozen.Provider.F.Sanity.JFunZero

/-!
# Frozen anchor `SmallParameterAllDim.jFun_zero` (packet FREEZE-FG)

F: source/first-order-every-dimension-2026-10-26.pdf, sanity lemma for jFun (ST-F-R; AUD-F1 F6, AUD-F2).

State DRAFT_SORRY (author approval by delegation, ruling D15 of `planning/RULINGS.md`). The statement
(docstring and declaration up to `:=`) is the approved text of `planning/drafts/ST-F-R/Defs.lean (sanity lemmas)`, byte for byte; only
the imports and the FROZEN_ANCHOR markers are new. Text changes listed by the rulings: none. The body between
the proof markers is exactly `by sorry`; a proof already found is kept in `planning/drafts/FREEZE-FG/proofs/`.
Quarantine: no module except this file may import this module, and none except this file and the provider may
import the provider, until the anchor is sealed.
Seal: prove the exact statement as `SmallParameterAllDim.Provider.F.jFun_zero` in the provider module
`SmallParameterAllDim.Frozen.Provider.F.Sanity.JFunZero` (never importing this module); then replace only the body by
`by exact SmallParameterAllDim.Provider.F.jFun_zero`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim

open MeasureTheory Filter Topology Set
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- `j_d(0) = 0`: `σ_d` lives on the unit sphere. (This alone would also hold for the zero measure, AUD-F1 F6;
`unitSphereProb_isProb` and `jFun_integrable` below check that `σ_d` is a probability measure and that the integral
defining `j_d` is genuine.) -/
theorem jFun_zero (d : ℕ) : jFun d 0 = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SmallParameterAllDim.Provider.F.jFun_zero
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SmallParameterAllDim
-- FROZEN_ANCHOR_SUFFIX_END
