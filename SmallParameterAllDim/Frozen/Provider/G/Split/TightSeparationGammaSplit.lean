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
# Provider of `SmallParameterAllDim.STG.SplitEquiv.tight_separation_gamma_split` (reserved by packet FREEZE-FG)

Implementation module of the DRAFT_SORRY frozen anchor `SmallParameterAllDim.Frozen.G.Split.TightSeparationGammaSplit` (`SmallParameterAllDim/Frozen/G/Split/TightSeparationGammaSplit.lean`).
Reserved export: `SmallParameterAllDim.Provider.G.SplitEquiv.tight_separation_gamma_split`, with exactly the anchor's statement. At freeze time this stub has no declaration; the
frozen anchor imports it (the guard requires it in the frozen prefix). It must never import the anchor module. While
the anchor is DRAFT_SORRY, no module other than the anchor may import this module (quarantine).

Filled by SEAL-PREP-1 (2026-12-12): the declaration below is the anchor's prefix text (docstring and declaration up to `:=`) byte for byte, except that the declared name is replaced by the reserved export `SmallParameterAllDim.Provider.G.SplitEquiv.tight_separation_gamma_split` (written `_root_.…` inside the anchor's own namespace, so the statement elaborates in the anchor's exact `namespace`/`open` context). Proof: the one kept by FREEZE-FG in `planning/drafts/FREEZE-FG/proofs/G-SplitEquiv.lean.txt`.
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

/-- `tight_separation_gamma_split`: ST-G's statement ↔ the conjunction of its two ST-G-R files. -/
theorem _root_.SmallParameterAllDim.Provider.G.SplitEquiv.tight_separation_gamma_split :
    (∀ (d : ℕ), 2 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ a A : ℝ, 0 < a ∧ a < A ∧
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
      P {ω | ¬ (a ≤ maxDev d (η (ξγ γ) ω) / γ ^ (2 / 3 : ℝ) ∧ maxDev d (η (ξγ γ) ω) / γ ^ (2 / 3 : ℝ) ≤ A)} ≤ ENNReal.ofReal ε) ↔
    (∀ (d : ℕ), 2 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧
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
      P {ω | A < maxDev d (η (ξγ γ) ω) / γ ^ (2 / 3 : ℝ)} ≤ ENNReal.ofReal ε) ∧
    (∀ (d : ℕ), 2 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧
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
      P {ω | maxDev d (η (ξγ γ) ω) / γ ^ (2 / 3 : ℝ) < a} ≤ ENNReal.ofReal ε) := by
  constructor
  · intro H
    refine ⟨fun d hd ε hε => ?_, fun d hd ε hε => ?_⟩
    · obtain ⟨a, A, ha, haA, H'⟩ := H d hd ε hε
      refine ⟨A, ha.trans haA, ?_⟩
      intro ξ₀ hξ₀ D hD ξγ hγ
      obtain ⟨t, ht, H''⟩ := H' ξ₀ hξ₀ D hD ξγ hγ
      refine ⟨t, ht, ?_⟩
      intro Ω _ P _ h hh η hη x hx
      refine (measure_mono fun ω hω => ?_).trans (H'' P h hh η hη x hx)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      intro hc
      linarith [hc.2]
    · obtain ⟨a, A, ha, haA, H'⟩ := H d hd ε hε
      refine ⟨a, ha, ?_⟩
      intro ξ₀ hξ₀ D hD ξγ hγ
      obtain ⟨t, ht, H''⟩ := H' ξ₀ hξ₀ D hD ξγ hγ
      refine ⟨t, ht, ?_⟩
      intro Ω _ P _ h hh η hη x hx
      refine (measure_mono fun ω hω => ?_).trans (H'' P h hh η hη x hx)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      intro hc
      linarith [hc.1]
  · rintro ⟨HU, HL⟩ d hd ε hε
    have hε2 : 0 < ε / 2 := by linarith
    obtain ⟨A, hA, HU'⟩ := HU d hd (ε / 2) hε2
    obtain ⟨a, ha, HL'⟩ := HL d hd (ε / 2) hε2
    refine ⟨a, max A (a + 1), ha, lt_max_of_lt_right (by linarith), ?_⟩
    intro ξ₀ hξ₀ D hD ξγ hγ
    obtain ⟨tu, htu, HU''⟩ := HU' ξ₀ hξ₀ D hD ξγ hγ
    obtain ⟨tl, htl, HL''⟩ := HL' ξ₀ hξ₀ D hD ξγ hγ
    refine ⟨min tu tl, lt_min htu htl, ?_⟩
    intro Ω _ P _ h hh η hη x hx
    have hxu : x ∈ Ioo (0 : ℝ) tu := ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩
    have hxl : x ∈ Ioo (0 : ℝ) tl := ⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩
    refine (measure_mono fun ω hω => ?_).trans
      ((measure_union_le _ _).trans ((add_le_add (HL'' P h hh η hη x hxl) (HU'' P h hh η hη x hxu)).trans
        (le_of_eq ?_)))
    · simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_contra hc
      push Not at hc
      exact hω ⟨hc.1, hc.2.trans (le_max_left _ _)⟩
    · rw [← ENNReal.ofReal_add hε2.le hε2.le]
      ring_nf

end SmallParameterAllDim.STG.SplitEquiv
