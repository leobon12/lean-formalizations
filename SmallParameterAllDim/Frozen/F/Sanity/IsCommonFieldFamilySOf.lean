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
import SmallParameterAllDim.Frozen.F.Defs.IsCommonFieldFamily
import SmallParameterAllDim.Frozen.F.Defs.IsCommonFieldFamilyS
import SmallParameterAllDim.Frozen.Provider.F.Sanity.IsCommonFieldFamilySOf

/-!
# Frozen anchor `SmallParameterAllDim.isCommonFieldFamilyS_of` (packet FREEZE-FG)

F: source/first-order-every-dimension-2026-10-26.pdf, sanity lemma for IsCommonFieldFamilyS (ST-F-R; AUD-F1 F6, AUD-F2).

State DRAFT_SORRY (author approval by delegation, ruling D15 of `planning/RULINGS.md`). The statement
(docstring and declaration up to `:=`) is the approved text of `planning/drafts/ST-F-R/Defs.lean (sanity lemmas)`, byte for byte; only
the imports and the FROZEN_ANCHOR markers are new. Text changes listed by the rulings: none. The body between
the proof markers is exactly `by sorry`; a proof already found is kept in `planning/drafts/FREEZE-FG/proofs/`.
Quarantine: no module except this file may import this module, and none except this file and the provider may
import the provider, until the anchor is sealed.
Seal: prove the exact statement as `SmallParameterAllDim.Provider.F.isCommonFieldFamilyS_of` in the provider module
`SmallParameterAllDim.Frozen.Provider.F.Sanity.IsCommonFieldFamilySOf` (never importing this module); then replace only the body by
`by exact SmallParameterAllDim.Provider.F.isCommonFieldFamilyS_of`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim

open MeasureTheory Filter Topology Set
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **The old common-field property implies the relaxed one** (AUD-F1 `isCommonFieldFamilyS_of`, `c ≡ 1`): the
relaxation only weakens the regularity clause. -/
theorem isCommonFieldFamilyS_of {d : ℕ} {N : (DistRd d → ContMetric d) → Prop} {γ₁ : ℝ}
    {D : ℝ → DistRd d → C(Rd d × Rd d, ℝ)} (hD : IsCommonFieldFamily d N γ₁ D) :
    IsCommonFieldFamilyS d N γ₁ D :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SmallParameterAllDim.Provider.F.isCommonFieldFamilyS_of
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SmallParameterAllDim
-- FROZEN_ANCHOR_SUFFIX_END
