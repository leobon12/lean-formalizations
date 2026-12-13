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
import SmallParameterAllDim.Frozen.F.Defs.IsParam
import SmallParameterAllDim.Frozen.F.Defs.SegPairing
import SmallParameterAllDim.Frozen.Provider.F.Thm11Lp

/-!
# Frozen anchor `SmallParameterAllDim.theorem11_lp` (packet FREEZE-FG)

F: source/first-order-every-dimension-2026-10-26.pdf, F p. 3, Theorem 1.1, (1.8) in Lp and (1.10); (1.7).

State DRAFT_SORRY (author approval by delegation, ruling D15 of `planning/RULINGS.md`). The statement
(docstring and declaration up to `:=`) is the approved text of `planning/drafts/ST-F-R/Thm11Lp.lean`, byte for byte; only
the imports and the FROZEN_ANCHOR markers are new. Text changes listed by the rulings: none. The body between
the proof markers is exactly `by sorry`; a proof already found is kept in `planning/drafts/FREEZE-FG/proofs/`.
Quarantine: no module except this file may import this module, and none except this file and the provider may
import the provider, until the anchor is sealed.
Seal: prove the exact statement as `SmallParameterAllDim.Provider.F.theorem11_lp` in the provider module
`SmallParameterAllDim.Frozen.Provider.F.Thm11Lp` (never importing this module); then replace only the body by
`by exact SmallParameterAllDim.Provider.F.theorem11_lp`.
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
/-- **F Theorem 1.1 in `Lp`** (F p. 3, (1.8) and (1.10)). For `d ≥ 2`, write `X_γ = (E_h(0, e₁) - 1)/γ` for a strong
assignment `E` at `(ξ, Q_d(ξ))`, `Q_d(ξ) = d/γ + γ/2`, normalized by `med E_h(0, e₁) = 1`.
(`Q_d(ξ) = d/γ + γ/2` means `IsParam d γ ξ`.)
* (1.8) For every `1 ≤ p < ∞`, `X_γ - H_d/d ∈ Lp` and `‖X_γ - H_d/d‖_p → 0` as `γ ↓ 0`, uniformly over the
  admissible `E` and probability spaces.
* (1.10) For every `1 ≤ p < ∞` and `0 < r < 1/24` there are deterministic `C`, `γ₀ > 0` with
  `‖X_γ - H_d/d‖_p ≤ C γ^r` for `0 < γ ≤ γ₀`. -/
theorem theorem11_lp :
    ∀ d : ℕ, 2 ≤ d →
    (∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → ∀ ε : ℝ, 0 < ε → ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ γ ∈ Ioc (0 : ℝ) γ₀, ∀ ξ : ℝ, IsParam d γ ξ →
      ∀ E : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) E → IsLowerMedianOne d E →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd d), IsNormalizedLGF h P →
        MemLp (fun ω => ((E (h ω)).1 (0, e₁ d) - 1) / γ - segPairing (h ω) 0 (e₁ d) / d) p P ∧
        eLpNorm (fun ω => ((E (h ω)).1 (0, e₁ d) - 1) / γ - segPairing (h ω) 0 (e₁ d) / d) p P ≤
          ENNReal.ofReal ε) ∧
    (∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → ∀ r : ℝ, 0 < r → r < 1 / 24 → ∃ C γ₀ : ℝ, 0 < γ₀ ∧
      ∀ γ ∈ Ioc (0 : ℝ) γ₀, ∀ ξ : ℝ, IsParam d γ ξ →
      ∀ E : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) E → IsLowerMedianOne d E →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd d), IsNormalizedLGF h P →
        MemLp (fun ω => ((E (h ω)).1 (0, e₁ d) - 1) / γ - segPairing (h ω) 0 (e₁ d) / d) p P ∧
        eLpNorm (fun ω => ((E (h ω)).1 (0, e₁ d) - 1) / γ - segPairing (h ω) 0 (e₁ d) / d) p P ≤
          ENNReal.ofReal (C * γ ^ r)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SmallParameterAllDim.Provider.F.theorem11_lp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SmallParameterAllDim
-- FROZEN_ANCHOR_SUFFIX_END
