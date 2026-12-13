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

/-!
# Provider of `SmallParameterAllDim.STG.SplitEquiv.exponent_selection_split` (reserved by packet FREEZE-FG)

Implementation module of the DRAFT_SORRY frozen anchor `SmallParameterAllDim.Frozen.G.Split.ExponentSelectionSplit` (`SmallParameterAllDim/Frozen/G/Split/ExponentSelectionSplit.lean`).
Reserved export: `SmallParameterAllDim.Provider.G.SplitEquiv.exponent_selection_split`, with exactly the anchor's statement. At freeze time this stub has no declaration; the
frozen anchor imports it (the guard requires it in the frozen prefix). It must never import the anchor module. While
the anchor is DRAFT_SORRY, no module other than the anchor may import this module (quarantine).

Filled by SEAL-PREP-1 (2026-12-12): the declaration below is the anchor's prefix text (docstring and declaration up to `:=`) byte for byte, except that the declared name is replaced by the reserved export `SmallParameterAllDim.Provider.G.SplitEquiv.exponent_selection_split` (written `_root_.…` inside the anchor's own namespace, so the statement elaborates in the anchor's exact `namespace`/`open` context). Proof: the one kept by FREEZE-FG in `planning/drafts/FREEZE-FG/proofs/G-SplitEquiv.lean.txt`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace SmallParameterAllDim.STG.SplitEquiv

open HigherDimLFPP (Rd e₁)
open HigherDimLQGMetric
open SmallParameterAllDim.STG

/-- `exponent_selection_split`: ST-G's statement ↔ the conjunction of its two ST-G-R files. -/
theorem _root_.SmallParameterAllDim.Provider.G.SplitEquiv.exponent_selection_split :
    (∀ (d : ℕ), 2 ≤ d →
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ ξγ : ℝ → ℝ,
      (∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
      (∀ s : ℝ, s < 2 / 3 →
        TendstoInMeasure P (fun γ ω => maxDev d (η (ξγ γ) ω) / γ ^ s) (𝓝[>] (0 : ℝ)) (fun _ => 0)) ∧
      ∀ s : ℝ, 2 / 3 < s → ∀ K : ℝ,
        Tendsto (fun γ : ℝ => P {ω | maxDev d (η (ξγ γ) ω) / γ ^ s ≤ K}) (𝓝[>] (0 : ℝ)) (𝓝 0)) ↔
    (∀ (d : ℕ), 2 ≤ d →
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ ξγ : ℝ → ℝ,
      (∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
      ∀ s : ℝ, s < 2 / 3 →
        TendstoInMeasure P (fun γ ω => maxDev d (η (ξγ γ) ω) / γ ^ s) (𝓝[>] (0 : ℝ)) (fun _ => 0)) ∧
    (∀ (d : ℕ), 2 ≤ d →
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ ξγ : ℝ → ℝ,
      (∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
      ∀ s : ℝ, 2 / 3 < s → ∀ K : ℝ,
        Tendsto (fun γ : ℝ => P {ω | maxDev d (η (ξγ γ) ω) / γ ^ s ≤ K}) (𝓝[>] (0 : ℝ)) (𝓝 0)) := by
  constructor
  · intro H
    refine ⟨?_, ?_⟩
    · intro d hd ξ₀ hξ₀ D hD ξγ hγ Ω _ P _ h hh η hη
      exact (H d hd ξ₀ hξ₀ D hD ξγ hγ P h hh η hη).1
    · intro d hd ξ₀ hξ₀ D hD ξγ hγ Ω _ P _ h hh η hη
      exact (H d hd ξ₀ hξ₀ D hD ξγ hγ P h hh η hη).2
  · rintro ⟨H1, H2⟩ d hd ξ₀ hξ₀ D hD ξγ hγ Ω _ P _ h hh η hη
    exact ⟨H1 d hd ξ₀ hξ₀ D hD ξγ hγ P h hh η hη, H2 d hd ξ₀ hξ₀ D hD ξγ hγ P h hh η hη⟩

end SmallParameterAllDim.STG.SplitEquiv
