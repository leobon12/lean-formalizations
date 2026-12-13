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
import SmallParameterAllDim.Frozen.G.Defs.MaxDev
import SmallParameterAllDim.Discharge.Batch4

/-!
# Provider of `SmallParameterAllDim.STG.moment_bound` (reserved by packet FREEZE-FG)

Implementation module of the DRAFT_SORRY frozen anchor `SmallParameterAllDim.Frozen.G.MomentBound` (`SmallParameterAllDim/Frozen/G/MomentBound.lean`).
Reserved export: `SmallParameterAllDim.Provider.G.moment_bound`, with exactly the anchor's statement. At freeze time this stub has no declaration; the
frozen anchor imports it (the guard requires it in the frozen prefix). It must never import the anchor module. While
the anchor is DRAFT_SORRY, no module other than the anchor may import this module (quarantine).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace SmallParameterAllDim.STG

open HigherDimLFPP (Rd e₁)
open HigherDimLQGMetric

/-- **(1.6)** (moment bound; Theorem A and Theorem B). -/
theorem _root_.SmallParameterAllDim.Provider.G.moment_bound :
    ∀ (d : ℕ), 2 ≤ d → ∀ p : ℝ, 0 < p → ∃ C : ℝ,
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∃ ξ₁ : ℝ, 0 < ξ₁ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ ξ ∈ Ioo (0 : ℝ) ξ₁,
      ∫⁻ ω, ENNReal.ofReal (maxDev d (η ξ ω)) ^ p ∂P ≤ ENNReal.ofReal (C * ξ ^ (2 * p / 3)) :=
  SmallParameterAllDim.G.Assembly.moment_bound SmallParameterAllDim.Discharge.prop72_all SmallParameterAllDim.Discharge.lemma74_all

end SmallParameterAllDim.STG
