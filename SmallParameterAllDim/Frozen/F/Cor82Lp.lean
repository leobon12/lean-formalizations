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
import SmallParameterAllDim.Frozen.F.Defs.IsFaceMedianOne
import SmallParameterAllDim.Frozen.F.Defs.IsParam
import SmallParameterAllDim.Frozen.F.Defs.QFace
import SmallParameterAllDim.Frozen.F.Defs.SegPairing
import SmallParameterAllDim.Frozen.Provider.F.Cor82Lp

/-!
# Frozen anchor `SmallParameterAllDim.corollary82_lp` (packet FREEZE-FG)

F: source/first-order-every-dimension-2026-10-26.pdf, F p. 20, Corollary 8.2 (in every finite Lp).

State DRAFT_SORRY (author approval by delegation, ruling D15 of `planning/RULINGS.md`). The statement
(docstring and declaration up to `:=`) is the approved text of `planning/drafts/ST-F-R/Cor82Lp.lean`, byte for byte; only
the imports and the FROZEN_ANCHOR markers are new. Text changes listed by the rulings: none. The body between
the proof markers is exactly `by sorry`; a proof already found is kept in `planning/drafts/FREEZE-FG/proofs/`.
Quarantine: no module except this file may import this module, and none except this file and the provider may
import the provider, until the anchor is sealed.
Seal: prove the exact statement as `SmallParameterAllDim.Provider.F.corollary82_lp` in the provider module
`SmallParameterAllDim.Frozen.Provider.F.Cor82Lp` (never importing this module); then replace only the body by
`by exact SmallParameterAllDim.Provider.F.corollary82_lp`.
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
/-- **F Corollary 8.2 in `Lp`** (F p. 20). For `d ≥ 2` and `1 ≤ p < ∞`, `(E_h(0, e₁) - 1)/γ - (H_d - q_d)/d → 0` in `Lp`
as `γ ↓ 0`, uniformly over the opposite-face-normalized strong assignments `E` at the parameters of `γ`. -/
theorem corollary82_lp :
    ∀ d : ℕ, 2 ≤ d →
    ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → ∀ ε : ℝ, 0 < ε → ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ γ ∈ Ioc (0 : ℝ) γ₀, ∀ ξ : ℝ, IsParam d γ ξ →
      ∀ E : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) E → IsFaceMedianOne d E →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd d), IsNormalizedLGF h P →
        MemLp (fun ω => ((E (h ω)).1 (0, e₁ d) - 1) / γ - (segPairing (h ω) 0 (e₁ d) - qFace d) / d) p P ∧
        eLpNorm (fun ω => ((E (h ω)).1 (0, e₁ d) - 1) / γ - (segPairing (h ω) 0 (e₁ d) - qFace d) / d)
          p P ≤ ENNReal.ofReal ε :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SmallParameterAllDim.Provider.F.corollary82_lp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SmallParameterAllDim
-- FROZEN_ANCHOR_SUFFIX_END
