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
import HigherDimLQGMetric.Frozen.NormLGFLawSpec
import HigherDimLQGMetric.Frozen.SubcriticalNonempty
import HigherDimLQGMetric.Frozen.Theorem12
import HigherDimLQGMetric.Select.GeodSelector
import HigherDimLQGMetric.Sec8.Geod
import ConformalDimension.Inputs.Proper
import SmallParameterAllDim.Bridge.DistExpTwo

/-!
# Provider of `SmallParameterAllDim.STG.hypotheses_nonempty` (reserved by packet FREEZE-FG)

Implementation module of the DRAFT_SORRY frozen anchor `SmallParameterAllDim.Frozen.G.HypothesesNonempty` (`SmallParameterAllDim/Frozen/G/HypothesesNonempty.lean`).
Reserved export: `SmallParameterAllDim.Provider.G.hypotheses_nonempty`, with exactly the anchor's statement. At freeze time this stub has no declaration; the
frozen anchor imports it (the guard requires it in the frozen prefix). It must never import the anchor module. While
the anchor is DRAFT_SORRY, no module other than the anchor may import this module (quarantine).

Filled by SEAL-PREP-1 (2026-12-12): the declaration below is the anchor's prefix text (docstring and declaration up to `:=`) byte for byte, except that the declared name is replaced by the reserved export `SmallParameterAllDim.Provider.G.hypotheses_nonempty` (written `_root_.…` inside the anchor's own namespace, so the statement elaborates in the anchor's exact `namespace`/`open` context). Proof: the one kept by FREEZE-FG in `planning/drafts/FREEZE-FG/proofs/G-HypothesesNonempty.lean.txt`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace SmallParameterAllDim.STG

open HigherDimLFPP (Rd e₁)
open HigherDimLQGMetric

/-- Non-vacuity of the whole hypothesis chain (family, field, geodesic family), every `d ≥ 2`. -/
theorem _root_.SmallParameterAllDim.Provider.G.hypotheses_nonempty :
    ∀ (d : ℕ), 2 ≤ d → ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∃ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (h : Ω → DistRd d), IsNormalizedLGF h P ∧
        ∃ η : ℝ → Ω → C(unitInterval, Rd d), (∀ ξ, Measurable (η ξ)) ∧
          ∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω) := by
  classical
  intro d hd
  -- the family on some `(0, ξf)`
  have hfam : ∃ ξf : ℝ, 0 < ξf ∧ ∃ D : ℝ → DistRd d → ContMetric d,
      ∀ ξ ∈ Ioo (0 : ℝ) ξf, IsStrongExpMetric d ξ (distExp d ξ) (D ξ) := by
    rcases (show d = 2 ∨ 3 ≤ d by omega) with rfl | h3
    · exact SmallParameterAllDim.family_nonempty_two
    · obtain ⟨ξs, hξs, hsub⟩ := subcritical_nonempty d hd
      have hex : ∀ ξ : ℝ, ∃ D : DistRd d → ContMetric d,
          ξ ∈ Ioo (0 : ℝ) ξs → IsStrongExpMetric d ξ (distExp d ξ) D := by
        intro ξ
        by_cases hξ : ξ ∈ Ioo (0 : ℝ) ξs
        · obtain ⟨D, hD, -⟩ := (theorem12 d ξ h3 hξ.1 (hsub ξ hξ)).1
          exact ⟨D, fun _ => hD⟩
        · obtain ⟨D, hD, -⟩ := (theorem12 d (ξs / 2) h3 (by positivity)
            (hsub _ ⟨by positivity, by linarith⟩)).1
          exact ⟨D, fun h => absurd h hξ⟩
      choose D hD using hex
      exact ⟨ξs, hξs, D, fun ξ hξ => hD ξ hξ⟩
  obtain ⟨ξf, hξf, D, hD⟩ := hfam
  obtain ⟨ξs, hξs, hsub⟩ := subcritical_nonempty d hd
  obtain ⟨hP, hh, -⟩ := normLGFLaw_spec d hd
  obtain ⟨sel, hsel, hselG⟩ := exists_measurable_geodSelector (d := d) 0 (e₁ d)
  set ξ₀ := min ξf ξs with hξ₀def
  have hξ₀ : 0 < ξ₀ := lt_min hξf hξs
  refine ⟨ξ₀, hξ₀, D, fun ξ hξ => hD ξ ⟨hξ.1, hξ.2.trans_le (min_le_left _ _)⟩,
    DistRd d, inferInstance, normLGFLaw d, hP, id, hh,
    fun ξ g => if ξ ∈ Ioo (0 : ℝ) ξ₀ then sel (D ξ g).1 else ContinuousMap.const _ 0, ?_, ?_⟩
  · intro ξ
    by_cases hξ : ξ ∈ Ioo (0 : ℝ) ξ₀
    · simp only [hξ, ↓reduceIte]
      have hDm : Measurable (D ξ) := (hD ξ ⟨hξ.1, hξ.2.trans_le (min_le_left _ _)⟩).measurable
      exact hsel.comp (measurable_subtype_coe.comp hDm)
    · simp only [hξ, ↓reduceIte]
      exact measurable_const
  · intro ξ hξ
    have hDξ := hD ξ ⟨hξ.1, hξ.2.trans_le (min_le_left _ _)⟩
    have hQ : Real.sqrt (2 * d) < distExp d ξ := hsub ξ ⟨hξ.1, hξ.2.trans_le (min_le_right _ _)⟩
    filter_upwards [ConformalDimension.strong_proper hd hξ.1 hQ hDξ (normLGFLaw d) id hh.1,
      hDξ.length (normLGFLaw d) id hh.1.isLGFPlusCont] with g hprop hlen
    have _ : ProperSpace (D ξ (id g)).Space := hprop
    have hex := sec8_exists_constSpeedGeod (D ξ (id g)) hlen 0 (e₁ d)
    simp only [hξ, ↓reduceIte]
    exact (hselG (D ξ g) hex).1

end SmallParameterAllDim.STG
