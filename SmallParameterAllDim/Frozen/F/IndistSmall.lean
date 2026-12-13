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
import SmallParameterAllDim.Frozen.F.Defs.NV
import SmallParameterAllDim.Frozen.Provider.F.IndistSmall

/-!
# Frozen anchor `SmallParameterAllDim.indist_small` (packet FREEZE-FG)

F: source/first-order-every-dimension-2026-10-26.pdf, p. 3, Section 1.2 (companion of commonField_indist, AUD-F3 M3).

State DRAFT_SORRY (author approval by delegation, ruling D15 of `planning/RULINGS.md`). The statement
(docstring and declaration up to `:=`) is the approved text of `planning/drafts/AUD-F3/Probe.lean`, byte for byte; only
the imports and the FROZEN_ANCHOR markers are new. Text changes listed by the rulings: new per AUD-F3 M3 (statement verbatim from AUD-F3/Probe.lean). The body between
the proof markers is exactly `by sorry`; a proof already found is kept in `planning/drafts/FREEZE-FG/proofs/`.
Quarantine: no module except this file may import this module, and none except this file and the provider may
import the provider, until the anchor is sealed.
Seal: prove the exact statement as `SmallParameterAllDim.Provider.F.indist_small` in the provider module
`SmallParameterAllDim.Frozen.Provider.F.IndistSmall` (never importing this module); then replace only the body by
`by exact SmallParameterAllDim.Provider.F.indist_small`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim

open MeasureTheory Filter Topology Set Asymptotics
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- Probe B: given non-vacuity, any two relaxed families agree on one a.s. event on a right
neighbourhood of `0` (no extra hypotheses beyond `1 ≤ d`). -/
theorem indist_small {d : ℕ} (hd : 1 ≤ d) {N : (DistRd d → ContMetric d) → Prop} (hnv : NV d N)
    {γ₁ γ₁' : ℝ} (h1 : 0 < γ₁) (h1' : 0 < γ₁')
    {D D' : ℝ → DistRd d → C(Rd d × Rd d, ℝ)}
    (hD : IsCommonFieldFamilyS d N γ₁ D) (hD' : IsCommonFieldFamilyS d N γ₁' D')
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistRd d) (hh : IsNormalizedLGF h P) :
    ∃ m : ℝ, 0 < m ∧ ∀ᵐ ω ∂P, ∀ γ ∈ Ioo (0 : ℝ) m, D γ (h ω) = D' γ (h ω) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SmallParameterAllDim.Provider.F.indist_small
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SmallParameterAllDim
-- FROZEN_ANCHOR_SUFFIX_END
