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
import SmallParameterAllDim.Frozen.G.Defs.IsSubseqLawLimit
import SmallParameterAllDim.Frozen.G.Defs.MaxDev
import SmallParameterAllDim.Frozen.G.Defs.RescaledPath
import SmallParameterAllDim.Discharge.Batch5

/-!
# Provider of `SmallParameterAllDim.STG.subseqLawLimit_exists` (reserved by packet FREEZE-FG)

Implementation module of the DRAFT_SORRY frozen anchor `SmallParameterAllDim.Frozen.G.SubseqLawLimitExists` (`SmallParameterAllDim/Frozen/G/SubseqLawLimitExists.lean`).
Reserved export: `SmallParameterAllDim.Provider.G.subseqLawLimit_exists`, with exactly the anchor's statement. At freeze time this stub has no declaration; the
frozen anchor imports it (the guard requires it in the frozen prefix). It must never import the anchor module. While
the anchor is DRAFT_SORRY, no module other than the anchor may import this module (quarantine).

Sealed at key 1 by the orchestrator: the anchor body is `by exact` this export (the DRAFT_SORRY wording above describes the reservation at freeze time).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace SmallParameterAllDim.STG

open HigherDimLFPP (Rd e₁)
open HigherDimLQGMetric

/-- Non-vacuity of the limit-law statements: weak subsequential limits exist. -/
theorem _root_.SmallParameterAllDim.Provider.G.subseqLawLimit_exists :
    ∀ (d : ℕ), 2 ≤ d →
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
      (∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
        IsSubseqLawLimit P (fun ξ ω => maxDev d (η ξ ω) / ξ ^ (2 / 3 : ℝ)) ν) ∧
      ∃ μ : Measure C(unitInterval, Rd d), IsProbabilityMeasure μ ∧
        IsSubseqLawLimit P (fun ξ ω => rescaledPath d (ξ ^ (2 / 3 : ℝ)) (η ξ ω)) μ :=
  SmallParameterAllDim.G.Assembly.subseqLawLimit_exists SmallParameterAllDim.Discharge.prop75_all (SmallParameterAllDim.G.path_tightness_of SmallParameterAllDim.Discharge.prop72_all SmallParameterAllDim.Discharge.lemma74_all SmallParameterAllDim.Discharge.lemma81_all)

end SmallParameterAllDim.STG
