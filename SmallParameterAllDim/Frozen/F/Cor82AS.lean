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
import SmallParameterAllDim.Frozen.F.Defs.IsFaceMedianOne
import SmallParameterAllDim.Frozen.F.Defs.QFace
import SmallParameterAllDim.Frozen.F.Defs.SegPairing
import SmallParameterAllDim.Frozen.Provider.F.Cor82AS

/-!
# Frozen anchor `SmallParameterAllDim.corollary82_as` (packet FREEZE-FG)

F: source/first-order-every-dimension-2026-10-26.pdf, F p. 20, Corollary 8.2 (almost surely; q_d < 0).

State DRAFT_SORRY (author approval by delegation, ruling D15 of `planning/RULINGS.md`). The statement
(docstring and declaration up to `:=`) is the approved text of `planning/drafts/ST-F-R/Cor82AS.lean`, byte for byte; only
the imports and the FROZEN_ANCHOR markers are new. Text changes listed by the rulings: none. The body between
the proof markers is exactly `by sorry`; a proof already found is kept in `planning/drafts/FREEZE-FG/proofs/`.
Quarantine: no module except this file may import this module, and none except this file and the provider may
import the provider, until the anchor is sealed.
Seal: prove the exact statement as `SmallParameterAllDim.Provider.F.corollary82_as` in the provider module
`SmallParameterAllDim.Frozen.Provider.F.Cor82AS` (never importing this module); then replace only the body by
`by exact SmallParameterAllDim.Provider.F.corollary82_as`.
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
/-- **F Corollary 8.2, almost surely, and `q_d < 0`** (F p. 20). For `d ≥ 2`: `q_d < 0`, and there is a common-field
family `D` of the opposite-face-normalized metrics (`IsFaceMedianOne`) such that on every pinned LGF, almost
surely, `(D^γ_h(0, e₁) - 1)/γ → (H_d - q_d)/d` as `γ ↓ 0` through all real `γ`. -/
theorem corollary82_as :
    ∀ d : ℕ, 2 ≤ d →
      qFace d < 0 ∧
      ∃ γ₁ : ℝ, 0 < γ₁ ∧ γ₁ ≤ Real.sqrt (2 * d) ∧
      ∃ D : ℝ → DistRd d → C(Rd d × Rd d, ℝ),
        IsCommonFieldFamilyS d (IsFaceMedianOne d) γ₁ D ∧
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (h : Ω → DistRd d), IsNormalizedLGF h P →
          ∀ᵐ ω ∂P, Tendsto (fun γ : ℝ => (D γ (h ω) (0, e₁ d) - 1) / γ) (𝓝[>] 0)
            (𝓝 ((segPairing (h ω) 0 (e₁ d) - qFace d) / d)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SmallParameterAllDim.Provider.F.corollary82_as
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SmallParameterAllDim
-- FROZEN_ANCHOR_SUFFIX_END
