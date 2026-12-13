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
import SmallParameterAllDim.Frozen.F.Defs.IsCommonFieldFamily
import SmallParameterAllDim.Frozen.F.Defs.IsCommonFieldFamilyS
import HigherDimLQGMetric.Limits.Median
import HigherDimLQGContinuity.Frozen.Prop18
import SmallParameterAllDim.Bridge.DistExpTwo
import HigherDimLQGMetric.Sphere.Var
import HigherDimLQGMetric.Field.SphereAvgBasic

/-!
# Provider of `SmallParameterAllDim.isCommonFieldFamilyS_of` (reserved by packet FREEZE-FG)

Implementation module of the DRAFT_SORRY frozen anchor `SmallParameterAllDim.Frozen.F.Sanity.IsCommonFieldFamilySOf` (`SmallParameterAllDim/Frozen/F/Sanity/IsCommonFieldFamilySOf.lean`).
Reserved export: `SmallParameterAllDim.Provider.F.isCommonFieldFamilyS_of`, with exactly the anchor's statement. At freeze time this stub has no declaration; the
frozen anchor imports it (the guard requires it in the frozen prefix). It must never import the anchor module. While
the anchor is DRAFT_SORRY, no module other than the anchor may import this module (quarantine).

Filled by SEAL-PREP-1 (2026-12-12): the declaration below is the anchor's prefix text (docstring and declaration up to `:=`) byte for byte, except that the declared name is replaced by the reserved export `SmallParameterAllDim.Provider.F.isCommonFieldFamilyS_of` (written `_root_.…` inside the anchor's own namespace, so the statement elaborates in the anchor's exact `namespace`/`open` context); the only other change is to binder brackets before the type colon (the explicit hypothesis binder(s) `hD` given the default `:= by assumption`), so that the guard's trivial seal body `by exact <export>` elaborates inside the anchor, where these binders are local hypotheses (PositiveQMetric precedent: its providers `upperExponent_finite`, `theorem12`). Types, binder names and order are unchanged; the simulated seal checks that the anchor's exact statement follows. Proof: the one kept by FREEZE-FG in `planning/drafts/FREEZE-FG/proofs/F-Defs-sanity.lean.txt`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim

open MeasureTheory Filter Topology Set
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)

/-- **The old common-field property implies the relaxed one** (AUD-F1 `isCommonFieldFamilyS_of`, `c ≡ 1`): the
relaxation only weakens the regularity clause. -/
theorem _root_.SmallParameterAllDim.Provider.F.isCommonFieldFamilyS_of {d : ℕ} {N : (DistRd d → ContMetric d) → Prop} {γ₁ : ℝ}
    {D : ℝ → DistRd d → C(Rd d × Rd d, ℝ)} (hD : IsCommonFieldFamily d N γ₁ D := by assumption) :
    IsCommonFieldFamilyS d N γ₁ D := by
  refine ⟨hD.1, hD.2.1, fun _ => 1, fun _ => one_pos, ?_⟩
  intro Ω _ P _ h hh
  filter_upwards [hD.2.2 P h hh] with ω hω
  intro γ₀ hγ₀ R hR
  simpa only [one_smul] using hω γ₀ hγ₀ R hR

end SmallParameterAllDim
