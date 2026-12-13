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
# Provider of `SmallParameterAllDim.exists_isParam` (reserved by packet FREEZE-FG)

Implementation module of the DRAFT_SORRY frozen anchor `SmallParameterAllDim.Frozen.F.Sanity.ExistsIsParam` (`SmallParameterAllDim/Frozen/F/Sanity/ExistsIsParam.lean`).
Reserved export: `SmallParameterAllDim.Provider.F.exists_isParam`, with exactly the anchor's statement. At freeze time this stub has no declaration; the
frozen anchor imports it (the guard requires it in the frozen prefix). It must never import the anchor module. While
the anchor is DRAFT_SORRY, no module other than the anchor may import this module (quarantine).

Filled by SEAL-PREP-1 (2026-12-12): the declaration below is the anchor's prefix text (docstring and declaration up to `:=`) byte for byte, except that the declared name is replaced by the reserved export `SmallParameterAllDim.Provider.F.exists_isParam` (written `_root_.…` inside the anchor's own namespace, so the statement elaborates in the anchor's exact `namespace`/`open` context); the only other change is to binder brackets before the type colon (the explicit hypothesis binder(s) `hd`, `hγ`, `hγ'` given the default `:= by assumption`), so that the guard's trivial seal body `by exact <export>` elaborates inside the anchor, where these binders are local hypotheses (PositiveQMetric precedent: its providers `upperExponent_finite`, `theorem12`). Types, binder names and order are unchanged; the simulated seal checks that the anchor's exact statement follows. Proof: the one kept by FREEZE-FG in `planning/drafts/FREEZE-FG/proofs/F-Defs-sanity.lean.txt`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim

open MeasureTheory Filter Topology Set
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)

/-- **Non-vacuity of `IsParam`** (every `d ≥ 2`, every `0 < γ < √(2d)`): `ξ = HigherDimLQGContinuity.xiOfGamma d γ`
(`xiOfGamma_spec`). -/
theorem _root_.SmallParameterAllDim.Provider.F.exists_isParam {d : ℕ} (hd : 2 ≤ d := by assumption) {γ : ℝ} (hγ : 0 < γ := by assumption) (hγ' : γ < Real.sqrt (2 * d) := by assumption) :
    ∃ ξ : ℝ, IsParam d γ ξ := by
  obtain ⟨hS, hQ⟩ := HigherDimLQGContinuity.xiOfGamma_spec hd (γ := γ) ⟨hγ, hγ'⟩
  exact ⟨_, hS.1, by rw [hQ, HigherDimLQGContinuity.gammaQ]⟩

end SmallParameterAllDim
