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
import SmallParameterAllDim.Frozen.G.Defs.RescaledPath
import SmallParameterAllDim.Discharge.Batch2

/-!
# Provider of `SmallParameterAllDim.STG.path_limit_laws_lower` (reserved by packet FREEZE-FG)

Implementation module of the DRAFT_SORRY frozen anchor `SmallParameterAllDim.Frozen.G.PathLimitLawsLower` (`SmallParameterAllDim/Frozen/G/PathLimitLawsLower.lean`).
Reserved export: `SmallParameterAllDim.Provider.G.path_limit_laws_lower`, with exactly the anchor's statement. At freeze time this stub has no declaration; the
frozen anchor imports it (the guard requires it in the frozen prefix). It must never import the anchor module. While
the anchor is DRAFT_SORRY, no module other than the anchor may import this module (quarantine).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace SmallParameterAllDim.STG

open HigherDimLFPP (Rd e₁)
open HigherDimLQGMetric

/-- **(1.14)** and the tail lower bound of every subsequential path limit. -/
theorem _root_.SmallParameterAllDim.Provider.G.path_limit_laws_lower :
    ∀ (d : ℕ), 2 ≤ d → ∃ C : ℝ, 0 < C ∧
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ μ : Measure C(unitInterval, Rd d), IsProbabilityMeasure μ →
      IsSubseqLawLimit P (fun ξ ω => rescaledPath d (ξ ^ (2 / 3 : ℝ)) (η ξ ω)) μ →
      (∀ a ∈ Ioc (0 : ℝ) 1, μ {x | ‖x‖ ≤ a} ≤ ENNReal.ofReal (C * a ^ ((d : ℝ) - 1))) ∧
      ∀ A : ℝ, 1 ≤ A → ENNReal.ofReal (1 / 4 * Real.exp (-C * A ^ 3)) ≤ μ {x | A < ‖x‖} :=
  SmallParameterAllDim.G.Assembly.path_limit_laws_lower SmallParameterAllDim.Discharge.mobCovHigh_holds

end SmallParameterAllDim.STG
