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
import SmallParameterAllDim.Frozen.F.Defs.IsFaceMedianOne
import SmallParameterAllDim.Frozen.F.Defs.IsLowerMedianOne
import SmallParameterAllDim.Frozen.F.Defs.IsParam
import SmallParameterAllDim.F.StrongSmul
import SmallParameterAllDim.R2.Inputs.Strong
import HigherDimLQGContinuity.Param.Prop18

/-!
# Provider of `SmallParameterAllDim.nonvacuity` (reserved by packet FREEZE-FG)

Implementation module of the DRAFT_SORRY frozen anchor `SmallParameterAllDim.Frozen.F.NonVacuity` (`SmallParameterAllDim/Frozen/F/NonVacuity.lean`).
Reserved export: `SmallParameterAllDim.Provider.F.nonvacuity`, with exactly the anchor's statement. At freeze time this stub has no declaration; the
frozen anchor imports it (the guard requires it in the frozen prefix). It must never import the anchor module. While
the anchor is DRAFT_SORRY, no module other than the anchor may import this module (quarantine).

PF-NV (packet of `planning/PLAN-F.md`): proved with `γ₁ = √(2d)`, `ξ = HigherDimLQGContinuity.xiOfGamma d γ`
(`xiOfGamma_spec`: subcritical, `distExp d ξ = d/γ + γ/2`), a strong assignment from
`SmallParameterAllDim.R2.Inputs.strongAtAll_spec`, rescaled by the inverse lower median of the point distance
(resp. the face distance) through `SmallParameterAllDim.F.exists_isLowerMedianOne` / `exists_isFaceMedianOne`
(`SmallParameterAllDim/F/StrongSmul.lean`, which proves `isStrongExpMetric_smul`). The statement is the anchor's
prefix text with only the declared name changed (no binders before the colon, so no binder adjustment).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)

/-- **Non-vacuity of the hypotheses.** For `d ≥ 2` and all small `γ > 0` there is `ξ` with `IsParam d γ ξ`, a strong
assignment at `(ξ, d/γ + γ/2)` with point median one, and one with opposite-face median one. -/
theorem _root_.SmallParameterAllDim.Provider.F.nonvacuity :
    ∀ d : ℕ, 2 ≤ d → ∃ γ₁ : ℝ, 0 < γ₁ ∧ ∀ γ ∈ Ioo (0 : ℝ) γ₁,
      ∃ ξ : ℝ, IsParam d γ ξ ∧
        (∃ E : DistRd d → ContMetric d,
          IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) E ∧ IsLowerMedianOne d E) ∧
        (∃ E : DistRd d → ContMetric d,
          IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) E ∧ IsFaceMedianOne d E) :=
by
  intro d hd
  have hs : (0 : ℝ) < Real.sqrt (2 * d) := Real.sqrt_pos.2 (by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith)
  refine ⟨Real.sqrt (2 * d), hs, fun γ hγ => ?_⟩
  obtain ⟨hS, hQ⟩ := HigherDimLQGContinuity.xiOfGamma_spec hd hγ
  have hQ' : distExp d (HigherDimLQGContinuity.xiOfGamma d γ) = (d : ℝ) / γ + γ / 2 := by
    rw [hQ, HigherDimLQGContinuity.gammaQ]
  have hE := SmallParameterAllDim.R2.Inputs.strongAtAll_spec hd hS
  rw [hQ'] at hE
  exact ⟨HigherDimLQGContinuity.xiOfGamma d γ, ⟨hS.1, hQ'⟩,
    SmallParameterAllDim.F.exists_isLowerMedianOne hd hE,
    SmallParameterAllDim.F.exists_isFaceMedianOne hd hE⟩

end SmallParameterAllDim
