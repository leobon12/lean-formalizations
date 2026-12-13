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
import SmallParameterAllDim.Frozen.F.Defs.IsCommonFieldFamilyS

/-!
# Provider of `SmallParameterAllDim.IsCommonFieldFamilyS.mono` (reserved by packet FREEZE-FG)

Implementation module of the DRAFT_SORRY frozen anchor `SmallParameterAllDim.Frozen.F.CommonFieldMono` (`SmallParameterAllDim/Frozen/F/CommonFieldMono.lean`).
Reserved export: `SmallParameterAllDim.Provider.F.IsCommonFieldFamilyS.mono`, with exactly the anchor's statement. At freeze time this stub has no declaration; the
frozen anchor imports it (the guard requires it in the frozen prefix). It must never import the anchor module. While
the anchor is DRAFT_SORRY, no module other than the anchor may import this module (quarantine).

Filled by SEAL-PREP-1 (2026-12-12): the declaration below is the anchor's prefix text (docstring and declaration up to `:=`) byte for byte, except that the declared name is replaced by the reserved export `SmallParameterAllDim.Provider.F.IsCommonFieldFamilyS.mono` (written `_root_.…` inside the anchor's own namespace, so the statement elaborates in the anchor's exact `namespace`/`open` context); the only other change is to binder brackets before the type colon (the explicit hypothesis binder(s) `hD`, `h21` given the default `:= by assumption`), so that the guard's trivial seal body `by exact <export>` elaborates inside the anchor, where these binders are local hypotheses (PositiveQMetric precedent: its providers `upperExponent_finite`, `theorem12`). Types, binder names and order are unchanged; the simulated seal checks that the anchor's exact statement follows. Proof: the one kept by FREEZE-FG in `planning/drafts/FREEZE-FG/proofs/F-AUD-F3-Probe.lean.txt`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim

open MeasureTheory Filter Topology Set Asymptotics
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)

/-- Probe A: `IsCommonFieldFamilyS` is monotone in `γ₁`. -/
theorem _root_.SmallParameterAllDim.Provider.F.IsCommonFieldFamilyS.mono {d : ℕ} {N : (DistRd d → ContMetric d) → Prop} {γ₁ γ₂ : ℝ}
    {D : ℝ → DistRd d → C(Rd d × Rd d, ℝ)} (hD : IsCommonFieldFamilyS d N γ₁ D := by assumption) (h21 : γ₂ ≤ γ₁ := by assumption) :
    IsCommonFieldFamilyS d N γ₂ D := by
  obtain ⟨hm, hv, c, hc, hcont⟩ := hD
  refine ⟨hm, fun γ hγ => hv γ ⟨hγ.1, hγ.2.trans_le h21⟩, c, hc, ?_⟩
  intro Ω _ P _ h hh
  filter_upwards [hcont P h hh] with ω hω γ₀ hγ₀ R hR
  exact (hω γ₀ ⟨hγ₀.1, hγ₀.2.trans_le h21⟩ R hR).mono_left
    (nhdsWithin_mono _ (Ioo_subset_Ioo_right h21))

end SmallParameterAllDim
