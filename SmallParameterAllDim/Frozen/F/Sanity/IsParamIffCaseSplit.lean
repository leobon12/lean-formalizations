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
import SmallParameterAllDim.Frozen.Provider.F.Sanity.IsParamIffCaseSplit

/-!
# Frozen anchor `SmallParameterAllDim.isParam_iff_caseSplit` (packet FREEZE-FG)

F: source/first-order-every-dimension-2026-10-26.pdf, sanity lemma for IsParam (ST-F-R; AUD-F1 F6, AUD-F2).

State DRAFT_SORRY (author approval by delegation, ruling D15 of `planning/RULINGS.md`). The statement
(docstring and declaration up to `:=`) is the approved text of `planning/drafts/ST-F-R/Defs.lean (sanity lemmas)`, byte for byte; only
the imports and the FROZEN_ANCHOR markers are new. Text changes listed by the rulings: none. The body between
the proof markers is exactly `by sorry`; a proof already found is kept in `planning/drafts/FREEZE-FG/proofs/`.
Quarantine: no module except this file may import this module, and none except this file and the provider may
import the provider, until the anchor is sealed.
Seal: prove the exact statement as `SmallParameterAllDim.Provider.F.isParam_iff_caseSplit` in the provider module
`SmallParameterAllDim.Frozen.Provider.F.Sanity.IsParamIffCaseSplit` (never importing this module); then replace only the body by
`by exact SmallParameterAllDim.Provider.F.isParam_iff_caseSplit`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim

open MeasureTheory Filter Topology Set
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **The uniform `IsParam` is ST-F's case split** (AUD-F2 `isParam_iff_distExp`, read from the uniform side, with
PR-DX2's `distExp_two_xiGamma` imported instead of assumed): for `d ≥ 2` and `0 < γ < √(2d)`, `IsParam d γ ξ` holds
iff `ξ > 0`, `ξ = ξ_γ = γ/d_γ` (Gwynne–Miller, `LQGMetric.xiGamma`) when `d = 2`, and `distExp d ξ = d/γ + γ/2`
when `d ≠ 2`. -/
theorem isParam_iff_caseSplit {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ : γ ∈ Ioo 0 (Real.sqrt (2 * d))) (ξ : ℝ) :
    IsParam d γ ξ ↔
      0 < ξ ∧ (d = 2 → ξ = LQGMetric.xiGamma γ) ∧ (d ≠ 2 → distExp d ξ = (d : ℝ) / γ + γ / 2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SmallParameterAllDim.Provider.F.isParam_iff_caseSplit
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SmallParameterAllDim
-- FROZEN_ANCHOR_SUFFIX_END
