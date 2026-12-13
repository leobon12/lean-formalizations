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
import SmallParameterAllDim.Frozen.F.Defs.IsLowerMedianOne
import SmallParameterAllDim.Frozen.F.Defs.SegLenPairing
import SmallParameterAllDim.Frozen.Provider.F.Thm12AS

/-!
# Frozen anchor `SmallParameterAllDim.theorem12_as` (packet FREEZE-FG)

F: source/first-order-every-dimension-2026-10-26.pdf, F p. 4, Theorem 1.2, (1.12), first sentence.

State DRAFT_SORRY (author approval by delegation, ruling D15 of `planning/RULINGS.md`). The statement
(docstring and declaration up to `:=`) is the approved text of `planning/drafts/ST-F-R/Thm12AS.lean`, byte for byte; only
the imports and the FROZEN_ANCHOR markers are new. Text changes listed by the rulings: none. The body between
the proof markers is exactly `by sorry`; a proof already found is kept in `planning/drafts/FREEZE-FG/proofs/`.
Quarantine: no module except this file may import this module, and none except this file and the provider may
import the provider, until the anchor is sealed.
Seal: prove the exact statement as `SmallParameterAllDim.Provider.F.theorem12_as` in the provider module
`SmallParameterAllDim.Frozen.Provider.F.Thm12AS` (never importing this module); then replace only the body by
`by exact SmallParameterAllDim.Provider.F.theorem12_as`.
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
/-- **F Theorem 1.2, almost surely** (F p. 4, (1.12)). There is a common-field family `D` of the point-median
normalized planar metrics such that on every pinned planar LGF (whole-plane GFF), on one event of probability
one, for every compact `K ⊂ ℝ²` and every `0 < β < 1/512`,
`sup_{x,y ∈ K} |(D^γ_h(x, y) - |x - y|)/γ - L_h(x, y)/2| = O(γ^β)` as `γ ↓ 0` (constants depend on `ω, K, β`). -/
theorem theorem12_as :
    ∃ γ₁ : ℝ, 0 < γ₁ ∧ γ₁ ≤ 2 ∧
    ∃ D : ℝ → DistRd 2 → C(Rd 2 × Rd 2, ℝ),
      IsCommonFieldFamilyS 2 (IsLowerMedianOne 2) γ₁ D ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd 2), IsNormalizedLGF h P →
        ∀ᵐ ω ∂P, ∀ K : Set (Rd 2), IsCompact K → ∀ β : ℝ, 0 < β → β < 1 / 512 →
          ∃ C γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ ∈ Ioc (0 : ℝ) γ₀, ∀ x ∈ K, ∀ y ∈ K,
            |(D γ (h ω) (x, y) - dist x y) / γ - segLenPairing (h ω) x y / 2| ≤ C * γ ^ β :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SmallParameterAllDim.Provider.F.theorem12_as
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SmallParameterAllDim
-- FROZEN_ANCHOR_SUFFIX_END
