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
import SmallParameterAllDim.Discharge.Batch2

/-!
# Provider of `SmallParameterAllDim.STG.neg_moments_gamma` (reserved by packet FREEZE-FG)

Implementation module of the DRAFT_SORRY frozen anchor `SmallParameterAllDim.Frozen.G.NegMomentsGamma` (`SmallParameterAllDim/Frozen/G/NegMomentsGamma.lean`).
Reserved export: `SmallParameterAllDim.Provider.G.neg_moments_gamma`, with exactly the anchor's statement. At freeze time this stub has no declaration; the
frozen anchor imports it (the guard requires it in the frozen prefix). It must never import the anchor module. While
the anchor is DRAFT_SORRY, no module other than the anchor may import this module (quarantine).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace SmallParameterAllDim.STG

open HigherDimLFPP (Rd e₁)
open HigherDimLQGMetric

/-- **Negative moments, γ-parameterization.** -/
theorem _root_.SmallParameterAllDim.Provider.G.neg_moments_gamma :
    ∀ (d : ℕ), 2 ≤ d → ∀ q : ℝ, 0 < q → q < (d : ℝ) - 1 → ∃ K : ℝ,
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ ξγ : ℝ → ℝ,
      (∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2) →
    ∃ γ₁ : ℝ, 0 < γ₁ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ γ ∈ Ioo (0 : ℝ) γ₁,
      ∫⁻ ω, ENNReal.ofReal (maxDev d (η (ξγ γ) ω) / γ ^ (2 / 3 : ℝ)) ^ (-q) ∂P ≤ ENNReal.ofReal K :=
  SmallParameterAllDim.G.Assembly.neg_moments_gamma SmallParameterAllDim.Discharge.mobCovHigh_holds

end SmallParameterAllDim.STG
