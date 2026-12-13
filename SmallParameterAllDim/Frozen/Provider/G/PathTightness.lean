import HigherDimLFPP.Frozen.E1
import HigherDimLQGMetric.Frozen.IsStrongExpMetric
import HigherDimLQGMetric.Frozen.IsNormalizedLGF
import HigherDimLQGMetric.Frozen.DistExp
import HigherDimLQGMetric.Select.GeodRel
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Order.LiminfLimsup
import SmallParameterAllDim.Frozen.G.Defs.RescaledPath
import SmallParameterAllDim.Discharge.Batch5

/-!
# Provider of `SmallParameterAllDim.STG.path_tightness` (reserved by packet FREEZE-FG)

Implementation module of the DRAFT_SORRY frozen anchor `SmallParameterAllDim.Frozen.G.PathTightness` (`SmallParameterAllDim/Frozen/G/PathTightness.lean`).
Reserved export: `SmallParameterAllDim.Provider.G.path_tightness`, with exactly the anchor's statement. At freeze time this stub has no declaration; the
frozen anchor imports it (the guard requires it in the frozen prefix). It must never import the anchor module. While
the anchor is DRAFT_SORRY, no module other than the anchor may import this module (quarantine).

Sealed at key 1 by the orchestrator: the anchor body is `by exact` this export (the DRAFT_SORRY wording above describes the reservation at freeze time).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace SmallParameterAllDim.STG

open HigherDimLFPP (Rd e₁)
open HigherDimLQGMetric

/-- **Theorem C** (tightness of the rescaled paths). -/
theorem _root_.SmallParameterAllDim.Provider.G.path_tightness :
    ∀ (d : ℕ), 2 ≤ d →
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∃ ξ₁ : ℝ, 0 < ξ₁ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₁, AEMeasurable (fun ω => rescaledPath d (ξ ^ (2 / 3 : ℝ)) (η ξ ω)) P) ∧
      ∀ ξs : ℕ → ℝ, (∀ n, 0 < ξs n) → Tendsto ξs atTop (𝓝 0) →
        IsTightMeasureSet (range fun n =>
          P.map (fun ω => rescaledPath d (ξs n ^ (2 / 3 : ℝ)) (η (ξs n) ω))) :=
  SmallParameterAllDim.G.path_tightness_of SmallParameterAllDim.Discharge.prop72_all SmallParameterAllDim.Discharge.lemma74_all SmallParameterAllDim.Discharge.lemma81_all

end SmallParameterAllDim.STG
