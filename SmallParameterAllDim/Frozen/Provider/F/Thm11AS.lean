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
import SmallParameterAllDim.Discharge.Batch5

/-!
# Provider of `SmallParameterAllDim.theorem11_as` (reserved by packet FREEZE-FG)

Implementation module of the DRAFT_SORRY frozen anchor `SmallParameterAllDim.Frozen.F.Thm11AS` (`SmallParameterAllDim/Frozen/F/Thm11AS.lean`).
Reserved export: `SmallParameterAllDim.Provider.F.theorem11_as`, with exactly the anchor's statement. At freeze time this stub has no declaration; the
frozen anchor imports it (the guard requires it in the frozen prefix). It must never import the anchor module. While
the anchor is DRAFT_SORRY, no module other than the anchor may import this module (quarantine).

Sealed at key 1 by the orchestrator: the anchor body is `by exact` this export (the DRAFT_SORRY wording above describes the reservation at freeze time).
-/

namespace SmallParameterAllDim

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)

/-- **F Theorem 1.1, almost surely** (F p. 3, (1.8)–(1.9)). For every `d ≥ 2` there is a common-field family
`D` of versions of the point-median-normalized metrics `D^γ_h` (`0 < γ < γ₁`; `IsCommonFieldFamilyS` with
`IsLowerMedianOne`) such that, on every pinned LGF, on one event of probability one:
* `(D^γ_h(0, e₁) - 1)/γ → H_d / d` as `γ ↓ 0` through all real `γ` (`𝓝[>] 0`), and
* for every `0 < β < β_d` (`β₂ = 1/512`, `β_d = 1/24` for `d ≥ 3`), `(D^γ_h(0, e₁) - 1)/γ - H_d/d = O(γ^β)`
  (the constant and the range depend on `ω` and `β`; one event for all `β`). -/
theorem _root_.SmallParameterAllDim.Provider.F.theorem11_as :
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
  SmallParameterAllDim.theorem11_as_of_inputs SmallParameterAllDim.Discharge.leads_two SmallParameterAllDim.Discharge.rhoInc_all SmallParameterAllDim.Discharge.pairSup_all

end SmallParameterAllDim
