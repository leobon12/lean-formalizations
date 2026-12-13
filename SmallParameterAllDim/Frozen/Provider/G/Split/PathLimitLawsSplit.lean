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

/-!
# Provider of `SmallParameterAllDim.STG.SplitEquiv.path_limit_laws_split` (reserved by packet FREEZE-FG)

Implementation module of the DRAFT_SORRY frozen anchor `SmallParameterAllDim.Frozen.G.Split.PathLimitLawsSplit` (`SmallParameterAllDim/Frozen/G/Split/PathLimitLawsSplit.lean`).
Reserved export: `SmallParameterAllDim.Provider.G.SplitEquiv.path_limit_laws_split`, with exactly the anchor's statement. At freeze time this stub has no declaration; the
frozen anchor imports it (the guard requires it in the frozen prefix). It must never import the anchor module. While
the anchor is DRAFT_SORRY, no module other than the anchor may import this module (quarantine).

Filled by SEAL-PREP-1 (2026-12-12): the declaration below is the anchor's prefix text (docstring and declaration up to `:=`) byte for byte, except that the declared name is replaced by the reserved export `SmallParameterAllDim.Provider.G.SplitEquiv.path_limit_laws_split` (written `_root_.…` inside the anchor's own namespace, so the statement elaborates in the anchor's exact `namespace`/`open` context). Proof: the one kept by FREEZE-FG in `planning/drafts/FREEZE-FG/proofs/G-SplitEquiv.lean.txt`; private copies of the helper(s) it uses: `pow_le`, `low_le`, `up_le`.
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

private theorem pow_le (d : ℕ) {C C' a : ℝ} (hC : C ≤ C') (ha : 0 ≤ a) :
    ENNReal.ofReal (C * a ^ ((d : ℝ) - 1)) ≤ ENNReal.ofReal (C' * a ^ ((d : ℝ) - 1)) :=
  ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg ha _))

private theorem low_le {C C' A : ℝ} (hC : C ≤ C') (hA : 0 ≤ A) :
    ENNReal.ofReal (1 / 4 * Real.exp (-C' * A ^ 3)) ≤ ENNReal.ofReal (1 / 4 * Real.exp (-C * A ^ 3)) := by
  apply ENNReal.ofReal_le_ofReal
  have h3 := pow_nonneg hA 3
  have : -C' * A ^ 3 ≤ -C * A ^ 3 := by nlinarith
  have := Real.exp_le_exp.2 this
  linarith

private theorem up_le {c c' C C' A : ℝ} (hc : c' ≤ c) (hC : C ≤ C') (hC' : 0 ≤ C') (hA : 0 ≤ A) :
    ENNReal.ofReal (C * Real.exp (-c * A ^ 3)) ≤ ENNReal.ofReal (C' * Real.exp (-c' * A ^ 3)) := by
  apply ENNReal.ofReal_le_ofReal
  have h3 := pow_nonneg hA 3
  have h1 : -c * A ^ 3 ≤ -c' * A ^ 3 := by nlinarith
  have h2 := Real.exp_le_exp.2 h1
  calc C * Real.exp (-c * A ^ 3) ≤ C' * Real.exp (-c * A ^ 3) :=
        mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
    _ ≤ C' * Real.exp (-c' * A ^ 3) := mul_le_mul_of_nonneg_left h2 hC'

/-- `path_limit_laws_split`: ST-G's statement ↔ the conjunction of its two ST-G-R files. -/
theorem _root_.SmallParameterAllDim.Provider.G.SplitEquiv.path_limit_laws_split :
    (∀ (d : ℕ), 2 ≤ d → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ μ : Measure C(unitInterval, Rd d), IsProbabilityMeasure μ →
      IsSubseqLawLimit P (fun ξ ω => rescaledPath d (ξ ^ (2 / 3 : ℝ)) (η ξ ω)) μ →
      (∀ᵐ x ∂μ, x 0 = 0 ∧ x 1 = 0 ∧ ∀ t : unitInterval, inner ℝ (x t) (e₁ d) = 0) ∧
      (∀ a ∈ Ioc (0 : ℝ) 1, μ {x | ‖x‖ ≤ a} ≤ ENNReal.ofReal (C * a ^ ((d : ℝ) - 1))) ∧
      ∀ A : ℝ, 1 ≤ A →
        ENNReal.ofReal (1 / 4 * Real.exp (-C * A ^ 3)) ≤ μ {x | A < ‖x‖} ∧
        μ {x | A < ‖x‖} ≤ ENNReal.ofReal (C * Real.exp (-c * A ^ 3))) ↔
    (∀ (d : ℕ), 2 ≤ d → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ μ : Measure C(unitInterval, Rd d), IsProbabilityMeasure μ →
      IsSubseqLawLimit P (fun ξ ω => rescaledPath d (ξ ^ (2 / 3 : ℝ)) (η ξ ω)) μ →
      (∀ᵐ x ∂μ, x 0 = 0 ∧ x 1 = 0 ∧ ∀ t : unitInterval, inner ℝ (x t) (e₁ d) = 0) ∧
      ∀ A : ℝ, 1 ≤ A → μ {x | A < ‖x‖} ≤ ENNReal.ofReal (C * Real.exp (-c * A ^ 3))) ∧
    (∀ (d : ℕ), 2 ≤ d → ∃ C : ℝ, 0 < C ∧
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ μ : Measure C(unitInterval, Rd d), IsProbabilityMeasure μ →
      IsSubseqLawLimit P (fun ξ ω => rescaledPath d (ξ ^ (2 / 3 : ℝ)) (η ξ ω)) μ →
      (∀ a ∈ Ioc (0 : ℝ) 1, μ {x | ‖x‖ ≤ a} ≤ ENNReal.ofReal (C * a ^ ((d : ℝ) - 1))) ∧
      ∀ A : ℝ, 1 ≤ A → ENNReal.ofReal (1 / 4 * Real.exp (-C * A ^ 3)) ≤ μ {x | A < ‖x‖}) := by
  constructor
  · intro H
    refine ⟨fun d hd => ?_, fun d hd => ?_⟩
    · obtain ⟨c, C, hc, hC, H'⟩ := H d hd
      refine ⟨c, C, hc, hC, ?_⟩
      intro ξ₀ hξ₀ D hD Ω _ P _ h hh η hη μ hμ hl
      obtain ⟨h0, -, h2⟩ := H' ξ₀ hξ₀ D hD P h hh η hη μ hμ hl
      exact ⟨h0, fun A hA => (h2 A hA).2⟩
    · obtain ⟨c, C, hc, hC, H'⟩ := H d hd
      refine ⟨C, hC, ?_⟩
      intro ξ₀ hξ₀ D hD Ω _ P _ h hh η hη μ hμ hl
      obtain ⟨-, h1, h2⟩ := H' ξ₀ hξ₀ D hD P h hh η hη μ hμ hl
      exact ⟨h1, fun A hA => (h2 A hA).1⟩
  · rintro ⟨Hu, Hl⟩ d hd
    obtain ⟨c, C₁, hc, hC₁, H₁⟩ := Hu d hd
    obtain ⟨C₂, hC₂, H₂⟩ := Hl d hd
    refine ⟨c, max C₁ C₂, hc, lt_max_of_lt_left hC₁, ?_⟩
    intro ξ₀ hξ₀ D hD Ω _ P _ h hh η hη μ hμ hl
    obtain ⟨h0, hup⟩ := H₁ ξ₀ hξ₀ D hD P h hh η hη μ hμ hl
    obtain ⟨hs, hlow⟩ := H₂ ξ₀ hξ₀ D hD P h hh η hη μ hμ hl
    refine ⟨h0, fun a ha => (hs a ha).trans (pow_le d (le_max_right _ _) ha.1.le), fun A hA => ?_⟩
    have hA0 : (0 : ℝ) ≤ A := by linarith
    exact ⟨(low_le (le_max_right _ _) hA0).trans (hlow A hA),
      (hup A hA).trans (up_le le_rfl (le_max_left _ _) (hC₁.le.trans (le_max_left _ _)) hA0)⟩

end SmallParameterAllDim.STG.SplitEquiv
