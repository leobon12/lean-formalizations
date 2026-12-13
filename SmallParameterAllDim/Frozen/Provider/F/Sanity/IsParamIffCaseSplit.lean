import HigherDimLQGMetric.Frozen.IsStrongExpMetric
import HigherDimLQGMetric.Frozen.IsNormalizedLGF
import HigherDimLQGMetric.Frozen.DistExp
import HigherDimLQGMetric.Frozen.NormLGFLaw
import HigherDimLQGMetric.Frozen.NormLGFLawSpec
import HigherDimLQGMetric.Frozen.BumpTest
import HigherDimLQGMetric.Frozen.UnitSphereProb
import HigherDimLQGContinuity.Frozen.SupDistLU
import HigherDimLQGContinuity.Frozen.IsMedianOne
import HigherDimLQGContinuity.Frozen.EuclidDistC
import HigherDimLFPP.Frozen.E1
import HigherDimLFPP.Upper.PolygonMeasure
import LQGMetric.Statement.LFPP
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Probability.Distributions.Gaussian.Real
import LQGMetric.Statement.Dimension
import SmallParameterAllDim.Frozen.F.Defs.IsParam
import HigherDimLQGMetric.Limits.Median
import HigherDimLQGContinuity.Frozen.Prop18
import SmallParameterAllDim.Bridge.DistExpTwo
import HigherDimLQGMetric.Sphere.Var
import HigherDimLQGMetric.Field.SphereAvgBasic

/-!
# Provider of `SmallParameterAllDim.isParam_iff_caseSplit` (reserved by packet FREEZE-FG)

Implementation module of the DRAFT_SORRY frozen anchor `SmallParameterAllDim.Frozen.F.Sanity.IsParamIffCaseSplit` (`SmallParameterAllDim/Frozen/F/Sanity/IsParamIffCaseSplit.lean`).
Reserved export: `SmallParameterAllDim.Provider.F.isParam_iff_caseSplit`, with exactly the anchor's statement. At freeze time this stub has no declaration; the
frozen anchor imports it (the guard requires it in the frozen prefix). It must never import the anchor module. While
the anchor is DRAFT_SORRY, no module other than the anchor may import this module (quarantine).

Filled by SEAL-PREP-1 (2026-12-12): the declaration below is the anchor's prefix text (docstring and declaration up to `:=`) byte for byte, except that the declared name is replaced by the reserved export `SmallParameterAllDim.Provider.F.isParam_iff_caseSplit` (written `_root_.…` inside the anchor's own namespace, so the statement elaborates in the anchor's exact `namespace`/`open` context); the only other change is to binder brackets before the type colon (the explicit data binder(s) `ξ` made implicit `{…}`; the explicit hypothesis binder(s) `hd`, `hγ` given the default `:= by assumption`), so that the guard's trivial seal body `by exact <export>` elaborates inside the anchor, where these binders are local hypotheses (PositiveQMetric precedent: its providers `upperExponent_finite`, `theorem12`). Types, binder names and order are unchanged; the simulated seal checks that the anchor's exact statement follows. Proof: the one kept by FREEZE-FG in `planning/drafts/FREEZE-FG/proofs/F-Defs-sanity.lean.txt`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim

open MeasureTheory Filter Topology Set
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)

/-- **The uniform `IsParam` is ST-F's case split** (AUD-F2 `isParam_iff_distExp`, read from the uniform side, with
PR-DX2's `distExp_two_xiGamma` imported instead of assumed): for `d ≥ 2` and `0 < γ < √(2d)`, `IsParam d γ ξ` holds
iff `ξ > 0`, `ξ = ξ_γ = γ/d_γ` (Gwynne–Miller, `LQGMetric.xiGamma`) when `d = 2`, and `distExp d ξ = d/γ + γ/2`
when `d ≠ 2`. -/
theorem _root_.SmallParameterAllDim.Provider.F.isParam_iff_caseSplit {d : ℕ} (hd : 2 ≤ d := by assumption) {γ : ℝ} (hγ : γ ∈ Ioo 0 (Real.sqrt (2 * d)) := by assumption) {ξ : ℝ} :
    IsParam d γ ξ ↔
      0 < ξ ∧ (d = 2 → ξ = LQGMetric.xiGamma γ) ∧ (d ≠ 2 → distExp d ξ = (d : ℝ) / γ + γ / 2) := by
  by_cases h2 : d = 2
  · subst h2
    have hγ2 : γ < 2 := by
      have := hγ.2
      rwa [sqrt_two_mul_two] at this
    constructor
    · rintro ⟨hξ, he⟩
      refine ⟨hξ, fun _ => ?_, fun h => absurd rfl h⟩
      have e1 := (HigherDimLQGContinuity.distExp_eq_gammaQ_iff le_rfl hγ hξ).1
        (by rw [he, HigherDimLQGContinuity.gammaQ])
      rw [e1, xiGamma_eq_xiOfGamma hγ.1 hγ2]
    · rintro ⟨hξ, hx, -⟩
      refine ⟨hξ, ?_⟩
      rw [hx rfl, distExp_two_xiGamma γ hγ.1 hγ2]
      norm_num
  · constructor
    · rintro ⟨hξ, he⟩
      exact ⟨hξ, fun h => absurd h h2, fun _ => he⟩
    · rintro ⟨hξ, -, he⟩
      exact ⟨hξ, he h2⟩

end SmallParameterAllDim
