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
import SmallParameterAllDim.Frozen.F.Defs.IsParam

/-!
# Frozen definition `SmallParameterAllDim.IsCommonFieldFamily` (packet FREEZE-FG)

F: source/first-order-every-dimension-2026-10-26.pdf, F p. 3, Section 1.2 (common-field version).

Whole-file definition anchor (state SEALED in `SmallParameterAllDim/Frozen/frozen-anchors.json`; author approval
by delegation, ruling D15 of `planning/RULINGS.md`). The declaration (docstring and body) is the approved text
of `planning/drafts/ST-F-R/Defs.lean`, byte for byte; only the imports are new. Text changes listed by the
rulings: none. Any byte change of this file fails the frozen-anchor guard
(`planning/tools/check_frozen_anchors_sp.py`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim

open MeasureTheory Filter Topology Set
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)

/-- **The common-field version** (F p. 3, §1.2: "the simultaneous approximation construction of [3,
Theorem 1.1] in dimension two and … the continuous mean-log construction of [4, Section 5] in dimensions at
least three"). `D : ℝ → 𝒟'(ℝ^d) → C(ℝ^d × ℝ^d, ℝ)` is one jointly measurable family, applied to the same field,
such that on `0 < γ < γ₁`:
* (version) for every `ξ` with `IsParam d γ ξ` (F (1.7)) and every strong assignment `E` at
  `(ξ, d/γ + γ/2)` with normalization `N`, `D γ` is a version of `E` on every pinned LGF on every
  probability space;
* (continuity) almost surely `γ ↦ D γ h` is continuous on `(0, γ₁)` for locally uniform convergence.
Two families with these properties agree on one almost-sure event for all `γ` in the common interval at which
admissible assignments exist (dense countable set and continuity; `nonvacuity` supplies them for all small `γ`).
The shape is that of `HigherDimLQGContinuity.theorem11_metric` (where `N = IsMedianOne`, `γ₁ = √(2d)`, and
`IsParam d γ ξ` makes `d/γ + γ/2 = distExp d ξ`). The statements use the relaxed form `IsCommonFieldFamilyS`
(continuity only up to a deterministic positive scalar; AUD-F1 F1, AUD-F2 finding 1); this form implies it
(`isCommonFieldFamilyS_of` in `Defs.lean`). -/
def IsCommonFieldFamily (d : ℕ) (N : (DistRd d → ContMetric d) → Prop) (γ₁ : ℝ)
    (D : ℝ → DistRd d → C(Rd d × Rd d, ℝ)) : Prop :=
  Measurable (Function.uncurry D) ∧
  (∀ γ ∈ Ioo (0 : ℝ) γ₁, ∀ ξ : ℝ, IsParam d γ ξ →
    ∀ E : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) E → N E →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsNormalizedLGF h P → ∀ᵐ ω ∂P, D γ (h ω) = (E (h ω)).1) ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistRd d), IsNormalizedLGF h P →
    ∀ᵐ ω ∂P, ∀ γ₀ ∈ Ioo (0 : ℝ) γ₁, ∀ R : ℝ, 0 < R →
      Tendsto (fun γ => HigherDimLQGContinuity.supDistLU d R (D γ (h ω)) (D γ₀ (h ω)))
        (𝓝[Ioo (0 : ℝ) γ₁] γ₀) (𝓝 0)

end SmallParameterAllDim
