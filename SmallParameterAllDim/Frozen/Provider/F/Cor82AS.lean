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
import SmallParameterAllDim.Discharge.Batch5

/-!
# Provider of `SmallParameterAllDim.corollary82_as` (reserved by packet FREEZE-FG)

Implementation module of the DRAFT_SORRY frozen anchor `SmallParameterAllDim.Frozen.F.Cor82AS` (`SmallParameterAllDim/Frozen/F/Cor82AS.lean`).
Reserved export: `SmallParameterAllDim.Provider.F.corollary82_as`, with exactly the anchor's statement. At freeze time this stub has no declaration; the
frozen anchor imports it (the guard requires it in the frozen prefix). It must never import the anchor module. While
the anchor is DRAFT_SORRY, no module other than the anchor may import this module (quarantine).

Sealed at key 1 by the orchestrator: the anchor body is `by exact` this export (the DRAFT_SORRY wording above describes the reservation at freeze time).
-/

namespace SmallParameterAllDim

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)

/-- **F Corollary 8.2, almost surely, and `q_d < 0`** (F p. 20). For `d ≥ 2`: `q_d < 0`, and there is a common-field
family `D` of the opposite-face-normalized metrics (`IsFaceMedianOne`) such that on every pinned LGF, almost
surely, `(D^γ_h(0, e₁) - 1)/γ → (H_d - q_d)/d` as `γ ↓ 0` through all real `γ`. -/
theorem _root_.SmallParameterAllDim.Provider.F.corollary82_as :
    ∀ d : ℕ, 2 ≤ d →
      qFace d < 0 ∧
      ∃ γ₁ : ℝ, 0 < γ₁ ∧ γ₁ ≤ Real.sqrt (2 * d) ∧
      ∃ D : ℝ → DistRd d → C(Rd d × Rd d, ℝ),
        IsCommonFieldFamilyS d (IsFaceMedianOne d) γ₁ D ∧
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (h : Ω → DistRd d), IsNormalizedLGF h P →
          ∀ᵐ ω ∂P, Tendsto (fun γ : ℝ => (D γ (h ω) (0, e₁ d) - 1) / γ) (𝓝[>] 0)
            (𝓝 ((segPairing (h ω) 0 (e₁ d) - qFace d) / d)) :=
  SmallParameterAllDim.corollary82_as_of_inputs SmallParameterAllDim.Discharge.leads_two SmallParameterAllDim.Discharge.rhoInc_all SmallParameterAllDim.Discharge.pairSup_all (fun d hd => SmallParameterAllDim.F.firstOrder_sup_Lp hd) (fun d hd => SmallParameterAllDim.F.pairHolder_moment d hd)

end SmallParameterAllDim
