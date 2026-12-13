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
import SmallParameterAllDim.Frozen.F.Defs.BetaD
import SmallParameterAllDim.Frozen.F.Defs.IsCommonFieldFamilyS
import SmallParameterAllDim.Frozen.F.Defs.IsLowerMedianOne
import SmallParameterAllDim.Frozen.F.Defs.SegPairing
import SmallParameterAllDim.Frozen.Provider.F.Thm11AS

/-!
# Frozen anchor `SmallParameterAllDim.theorem11_as` (packet FREEZE-FG)

F: source/first-order-every-dimension-2026-10-26.pdf, F p. 3, Theorem 1.1, (1.8)-(1.9); (1.7); Section 1.2.

State DRAFT_SORRY (author approval by delegation, ruling D15 of `planning/RULINGS.md`). The statement
(docstring and declaration up to `:=`) is the approved text of `planning/drafts/ST-F-R/Thm11AS.lean`, byte for byte; only
the imports and the FROZEN_ANCHOR markers are new. Text changes listed by the rulings: none. The body between
the proof markers is exactly `by sorry`; a proof already found is kept in `planning/drafts/FREEZE-FG/proofs/`.
Quarantine: no module except this file may import this module, and none except this file and the provider may
import the provider, until the anchor is sealed.
Seal: prove the exact statement as `SmallParameterAllDim.Provider.F.theorem11_as` in the provider module
`SmallParameterAllDim.Frozen.Provider.F.Thm11AS` (never importing this module); then replace only the body by
`by exact SmallParameterAllDim.Provider.F.theorem11_as`.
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
/-- **F Theorem 1.1, almost surely** (F p. 3, (1.8)–(1.9)). For every `d ≥ 2` there is a common-field family
`D` of versions of the point-median-normalized metrics `D^γ_h` (`0 < γ < γ₁`; `IsCommonFieldFamilyS` with
`IsLowerMedianOne`) such that, on every pinned LGF, on one event of probability one:
* `(D^γ_h(0, e₁) - 1)/γ → H_d / d` as `γ ↓ 0` through all real `γ` (`𝓝[>] 0`), and
* for every `0 < β < β_d` (`β₂ = 1/512`, `β_d = 1/24` for `d ≥ 3`), `(D^γ_h(0, e₁) - 1)/γ - H_d/d = O(γ^β)`
  (the constant and the range depend on `ω` and `β`; one event for all `β`). -/
theorem theorem11_as :
    ∀ d : ℕ, 2 ≤ d →
    ∃ γ₁ : ℝ, 0 < γ₁ ∧ γ₁ ≤ Real.sqrt (2 * d) ∧
    ∃ D : ℝ → DistRd d → C(Rd d × Rd d, ℝ),
      IsCommonFieldFamilyS d (IsLowerMedianOne d) γ₁ D ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd d), IsNormalizedLGF h P →
        ∀ᵐ ω ∂P,
          Tendsto (fun γ : ℝ => (D γ (h ω) (0, e₁ d) - 1) / γ) (𝓝[>] 0)
            (𝓝 (segPairing (h ω) 0 (e₁ d) / d)) ∧
          ∀ β : ℝ, 0 < β → β < betaD d →
            (fun γ : ℝ => (D γ (h ω) (0, e₁ d) - 1) / γ - segPairing (h ω) 0 (e₁ d) / d)
              =O[𝓝[>] 0] fun γ : ℝ => γ ^ β :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SmallParameterAllDim.Provider.F.theorem11_as
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SmallParameterAllDim
-- FROZEN_ANCHOR_SUFFIX_END
