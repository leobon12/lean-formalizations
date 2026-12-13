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
# Frozen definition `SmallParameterAllDim.IsCommonFieldFamilyS` (packet FREEZE-FG)

F: source/first-order-every-dimension-2026-10-26.pdf, F p. 3, Section 1.2 and (1.7); p. 9 (I3); p. 20 (AUD-F1 F1).

Whole-file definition anchor (state SEALED in `SmallParameterAllDim/Frozen/frozen-anchors.json`; author approval
by delegation, ruling D15 of `planning/RULINGS.md`). The declaration (docstring and body) is the approved text
of `planning/drafts/ST-F-R/Defs.lean`, byte for byte; only the imports are new. Text changes listed by the
rulings: AUD-F3 M1: docstring sentence on the face-normalization scalar replaced by AUD-F3's exact text. Any byte change of this file fails the frozen-anchor guard
(`planning/tools/check_frozen_anchors_sp.py`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim

open MeasureTheory Filter Topology Set
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)

/-- **The common-field version, continuous up to a deterministic positive scalar** (AUD-F1 F1 =
`IsCommonFieldFamilyS` of `planning/drafts/AUD-F1/Fix.lean`; equivalent to AUD-F2 finding 1's
`IsCommonFieldFamily'` with `c ↦ c⁻¹`). As `IsCommonFieldFamily`, except that the almost-sure continuity in `γ` is
required of `c γ • D γ` for one deterministic `c : ℝ → ℝ` with `c > 0`: F's version is `D^γ = ρ^{ξ(γ)}/m_{ξ(γ)}`
with `ρ^ξ` a.s. continuous in `ξ` ([3] via F's (I3), p. 9; [4] §5) and `m` deterministic, and F never claims that
`γ ↦ m_{ξ(γ)}` (or the opposite-face median of Corollary 8.2) is continuous. F's constructions satisfy it: `d ≥ 3`,
`c ≡ 1` (`HigherDimLQGContinuity.theorem11_metric`); `d = 2`, `c γ = m_{ξ(γ)}`, `c γ • D γ = ρ^{ξ(γ)}`; the
opposite-face normalization, `c γ` = the deterministic face median of the continuous family `ρ^{ξ(γ)}` (that is,
`m_{ξ(γ)} M(γ)` in `d = 2` and `M(γ)` in `d ≥ 3`, `M` the face median of the point-normalized family).
Two families with these properties agree on one almost-sure event for all `γ` in the common interval at which
admissible assignments exist (`commonField_indist`; `nonvacuity` supplies them for all small `γ`), so this pins
F's "simultaneous version" up to indistinguishability. -/
def IsCommonFieldFamilyS (d : ℕ) (N : (DistRd d → ContMetric d) → Prop) (γ₁ : ℝ)
    (D : ℝ → DistRd d → C(Rd d × Rd d, ℝ)) : Prop :=
  Measurable (Function.uncurry D) ∧
  (∀ γ ∈ Ioo (0 : ℝ) γ₁, ∀ ξ : ℝ, IsParam d γ ξ →
    ∀ E : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) E → N E →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsNormalizedLGF h P → ∀ᵐ ω ∂P, D γ (h ω) = (E (h ω)).1) ∧
  ∃ c : ℝ → ℝ, (∀ γ, 0 < c γ) ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistRd d), IsNormalizedLGF h P →
    ∀ᵐ ω ∂P, ∀ γ₀ ∈ Ioo (0 : ℝ) γ₁, ∀ R : ℝ, 0 < R →
      Tendsto (fun γ => HigherDimLQGContinuity.supDistLU d R (c γ • D γ (h ω)) (c γ₀ • D γ₀ (h ω)))
        (𝓝[Ioo (0 : ℝ) γ₁] γ₀) (𝓝 0)

end SmallParameterAllDim
