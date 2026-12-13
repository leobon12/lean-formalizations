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
import SmallParameterAllDim.Frozen.F.Defs.IsLowerMedianOne
import SmallParameterAllDim.Frozen.Provider.F.Sanity.IsMedianOneOfIsLowerMedianOne

/-!
# Frozen anchor `SmallParameterAllDim.isMedianOne_of_isLowerMedianOne` (packet FREEZE-FG)

F: source/first-order-every-dimension-2026-10-26.pdf, sanity lemma for IsLowerMedianOne (ST-F-R; AUD-F1 F6, AUD-F2).

State DRAFT_SORRY (author approval by delegation, ruling D15 of `planning/RULINGS.md`). The statement
(docstring and declaration up to `:=`) is the approved text of `planning/drafts/ST-F-R/Defs.lean (sanity lemmas)`, byte for byte; only
the imports and the FROZEN_ANCHOR markers are new. Text changes listed by the rulings: none. The body between
the proof markers is exactly `by sorry`; a proof already found is kept in `planning/drafts/FREEZE-FG/proofs/`.
Quarantine: no module except this file may import this module, and none except this file and the provider may
import the provider, until the anchor is sealed.
Seal: prove the exact statement as `SmallParameterAllDim.Provider.F.isMedianOne_of_isLowerMedianOne` in the provider module
`SmallParameterAllDim.Frozen.Provider.F.Sanity.IsMedianOneOfIsLowerMedianOne` (never importing this module); then replace only the body by
`by exact SmallParameterAllDim.Provider.F.isMedianOne_of_isLowerMedianOne`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim

open MeasureTheory Filter Topology Set
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- The point-median normalization of F is the median-one normalization of `HigherDimLQGContinuity`
(`IsMedianOne`, the hypothesis of `theorem11_metric`): a lower median equal to `1` is a median.
(The converse holds for strong assignments by `HigherDimLQGMetric.lemma103_lowerMedian_eq`.) -/
theorem isMedianOne_of_isLowerMedianOne {d : ℕ} (hd : 2 ≤ d) {E : DistRd d → ContMetric d}
    (hX : Measurable fun g => (E g).1 (0, e₁ d)) (hE : IsLowerMedianOne d E) :
    HigherDimLQGContinuity.IsMedianOne d E :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SmallParameterAllDim.Provider.F.isMedianOne_of_isLowerMedianOne
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SmallParameterAllDim
-- FROZEN_ANCHOR_SUFFIX_END
