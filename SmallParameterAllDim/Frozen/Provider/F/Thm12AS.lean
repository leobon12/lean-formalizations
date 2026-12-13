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
import SmallParameterAllDim.Discharge.Batch5

/-!
# Provider of `SmallParameterAllDim.theorem12_as` (reserved by packet FREEZE-FG)

Implementation module of the DRAFT_SORRY frozen anchor `SmallParameterAllDim.Frozen.F.Thm12AS` (`SmallParameterAllDim/Frozen/F/Thm12AS.lean`).
Reserved export: `SmallParameterAllDim.Provider.F.theorem12_as`, with exactly the anchor's statement. At freeze time this stub has no declaration; the
frozen anchor imports it (the guard requires it in the frozen prefix). It must never import the anchor module. While
the anchor is DRAFT_SORRY, no module other than the anchor may import this module (quarantine).

Sealed at key 1 by the orchestrator: the anchor body is `by exact` this export (the DRAFT_SORRY wording above describes the reservation at freeze time).
-/

namespace SmallParameterAllDim

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)

/-- **F Theorem 1.2, almost surely** (F p. 4, (1.12)). There is a common-field family `D` of the point-median
normalized planar metrics such that on every pinned planar LGF (whole-plane GFF), on one event of probability
one, for every compact `K ⊂ ℝ²` and every `0 < β < 1/512`,
`sup_{x,y ∈ K} |(D^γ_h(x, y) - |x - y|)/γ - L_h(x, y)/2| = O(γ^β)` as `γ ↓ 0` (constants depend on `ω, K, β`). -/
theorem _root_.SmallParameterAllDim.Provider.F.theorem12_as :
    ∃ γ₁ : ℝ, 0 < γ₁ ∧ γ₁ ≤ 2 ∧
    ∃ D : ℝ → DistRd 2 → C(Rd 2 × Rd 2, ℝ),
      IsCommonFieldFamilyS 2 (IsLowerMedianOne 2) γ₁ D ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd 2), IsNormalizedLGF h P →
        ∀ᵐ ω ∂P, ∀ K : Set (Rd 2), IsCompact K → ∀ β : ℝ, 0 < β → β < 1 / 512 →
          ∃ C γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ ∈ Ioc (0 : ℝ) γ₀, ∀ x ∈ K, ∀ y ∈ K,
            |(D γ (h ω) (x, y) - dist x y) / γ - segLenPairing (h ω) x y / 2| ≤ C * γ ^ β :=
  SmallParameterAllDim.theorem12_as_of_inputs SmallParameterAllDim.Discharge.leads_two (fun {_} h0 hc hP {_} hX => SmallParameterAllDim.F.prop61_pathwise_spatial le_rfl (SmallParameterAllDim.F.firstOrder_sup_Lp le_rfl) (SmallParameterAllDim.F.phiXi_sub_one_rate le_rfl (SmallParameterAllDim.F.firstOrder_sup_Lp le_rfl)) (SmallParameterAllDim.F.pairSup_moment 2 le_rfl) h0 hc hP hX)

end SmallParameterAllDim
