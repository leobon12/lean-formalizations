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
import SmallParameterAllDim.Frozen.F.Defs.IsCommonFieldFamilyS
import SmallParameterAllDim.Frozen.Provider.F.CommonFieldMono

/-!
# Frozen anchor `SmallParameterAllDim.IsCommonFieldFamilyS.mono` (packet FREEZE-FG)

F: source/first-order-every-dimension-2026-10-26.pdf, p. 3, Section 1.2 (companion of commonField_indist, AUD-F3 M3).

State DRAFT_SORRY (author approval by delegation, ruling D15 of `planning/RULINGS.md`). The statement
(docstring and declaration up to `:=`) is the approved text of `planning/drafts/AUD-F3/Probe.lean`, byte for byte; only
the imports and the FROZEN_ANCHOR markers are new. Text changes listed by the rulings: new per AUD-F3 M3 (statement verbatim from AUD-F3/Probe.lean). The body between
the proof markers is exactly `by sorry`; a proof already found is kept in `planning/drafts/FREEZE-FG/proofs/`.
Quarantine: no module except this file may import this module, and none except this file and the provider may
import the provider, until the anchor is sealed.
Seal: prove the exact statement as `SmallParameterAllDim.Provider.F.IsCommonFieldFamilyS.mono` in the provider module
`SmallParameterAllDim.Frozen.Provider.F.CommonFieldMono` (never importing this module); then replace only the body by
`by exact SmallParameterAllDim.Provider.F.IsCommonFieldFamilyS.mono`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim

open MeasureTheory Filter Topology Set Asymptotics
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- Probe A: `IsCommonFieldFamilyS` is monotone in `γ₁`. -/
theorem IsCommonFieldFamilyS.mono {d : ℕ} {N : (DistRd d → ContMetric d) → Prop} {γ₁ γ₂ : ℝ}
    {D : ℝ → DistRd d → C(Rd d × Rd d, ℝ)} (hD : IsCommonFieldFamilyS d N γ₁ D) (h21 : γ₂ ≤ γ₁) :
    IsCommonFieldFamilyS d N γ₂ D :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SmallParameterAllDim.Provider.F.IsCommonFieldFamilyS.mono
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SmallParameterAllDim
-- FROZEN_ANCHOR_SUFFIX_END
