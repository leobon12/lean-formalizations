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
import SmallParameterAllDim.G.Assembly.GeodesicAeUnique

/-!
# Provider of `SmallParameterAllDim.STG.geodesic_ae_unique` (reserved by packet FREEZE-FG)

Implementation module of the DRAFT_SORRY frozen anchor `SmallParameterAllDim.Frozen.G.GeodesicAeUnique` (`SmallParameterAllDim/Frozen/G/GeodesicAeUnique.lean`).
Reserved export: `SmallParameterAllDim.Provider.G.geodesic_ae_unique`, with exactly the anchor's statement. At freeze time this stub has no declaration; the
frozen anchor imports it (the guard requires it in the frozen prefix). It must never import the anchor module. While
the anchor is DRAFT_SORRY, no module other than the anchor may import this module (quarantine).

Filled by SEAL-PREP-1 (2026-12-12): the declaration below is the anchor's prefix text (docstring and declaration up to `:=`) byte for byte, except that the declared name is replaced by the reserved export `SmallParameterAllDim.Provider.G.geodesic_ae_unique` (written `_root_.…` inside the anchor's own namespace). Proof: `exact SmallParameterAllDim.G.Assembly.geodesic_ae_unique` (landed module `SmallParameterAllDim.G.Assembly.GeodesicAeUnique`, packet PG-A2, which states the same text).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace SmallParameterAllDim.STG

open HigherDimLFPP (Rd e₁)
open HigherDimLQGMetric

/-- **Theorem A** (existence and a.s. uniqueness of the geodesic). -/
theorem _root_.SmallParameterAllDim.Provider.G.geodesic_ae_unique :
    ∀ (d : ℕ), 2 ≤ d →
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∃ ξ₁ : ℝ, 0 < ξ₁ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₁, ∀ᵐ ω ∂P,
        ∃! η : C(unitInterval, Rd d), IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) η) ∧
      (∃ η : ℝ → Ω → C(unitInterval, Rd d), (∀ ξ, Measurable (η ξ)) ∧
        ∀ ξ ∈ Ioo (0 : ℝ) ξ₁, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω))
      ∧ ∀ η : ℝ → Ω → C(unitInterval, Rd d), ∀ ξ ∈ Ioo (0 : ℝ) ξ₁,
          (∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) → AEMeasurable (η ξ) P := by
  exact SmallParameterAllDim.G.Assembly.geodesic_ae_unique

end SmallParameterAllDim.STG
