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
import SmallParameterAllDim.Frozen.F.Defs.IsParam
import SmallParameterAllDim.Frozen.Provider.F.CommonFieldIndist

/-!
# Frozen anchor `SmallParameterAllDim.commonField_indist` (packet FREEZE-FG)

F: source/first-order-every-dimension-2026-10-26.pdf, F p. 3, Section 1.2 (companion, AUD-F1 F5, AUD-F2 2(c)).

State DRAFT_SORRY (author approval by delegation, ruling D15 of `planning/RULINGS.md`). The statement
(docstring and declaration up to `:=`) is the approved text of `planning/drafts/ST-F-R/CommonFieldIndist.lean`, byte for byte; only
the imports and the FROZEN_ANCHOR markers are new. Text changes listed by the rulings: none. The body between
the proof markers is exactly `by sorry`; a proof already found is kept in `planning/drafts/FREEZE-FG/proofs/`.
Quarantine: no module except this file may import this module, and none except this file and the provider may
import the provider, until the anchor is sealed.
Seal: prove the exact statement as `SmallParameterAllDim.Provider.F.commonField_indist` in the provider module
`SmallParameterAllDim.Frozen.Provider.F.CommonFieldIndist` (never importing this module); then replace only the body by
`by exact SmallParameterAllDim.Provider.F.commonField_indist`.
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
/-- **Indistinguishability of common-field families.** Any two families with `IsCommonFieldFamilyS` agree, on one
almost-sure event, at every `γ` of the common interval, provided admissible assignments exist there (this is what
`nonvacuity` supplies for all small `γ`). -/
theorem commonField_indist {d : ℕ} (hd : 1 ≤ d) {N : (DistRd d → ContMetric d) → Prop} {γ₁ γ₁' : ℝ}
    {D D' : ℝ → DistRd d → C(Rd d × Rd d, ℝ)}
    (hD : IsCommonFieldFamilyS d N γ₁ D) (hD' : IsCommonFieldFamilyS d N γ₁' D')
    (hne : ∀ γ ∈ Ioo (0 : ℝ) (min γ₁ γ₁'), ∃ ξ : ℝ, IsParam d γ ξ ∧
      ∃ E : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) E ∧ N E)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistRd d) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, ∀ γ ∈ Ioo (0 : ℝ) (min γ₁ γ₁'), D γ (h ω) = D' γ (h ω) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SmallParameterAllDim.Provider.F.commonField_indist
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SmallParameterAllDim
-- FROZEN_ANCHOR_SUFFIX_END
