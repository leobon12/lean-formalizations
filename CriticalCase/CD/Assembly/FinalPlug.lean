import CriticalCase.CD.Assembly.Final
import CriticalCase.CD.Rooting.FieldRooting
import CriticalCase.CD.Rooting.RootedPlug
import CriticalCase.CD.Rooting.RootIdentification
import CriticalCase.CD.Main.RootedLocalBound

/-!
# FINAL, unconditional: the implementation of `CriticalCase.CD.theorem12_crit`

`theorem12_crit_impl` is `theorem12_crit_impl_of` (packet P-CD-E-FINAL, `CriticalCase/CD/Assembly/Final.lean`) with its four
predecessor steps supplied: FS `CriticalCase.CD.Rooting.lintegral_rooting_crit_field`, RLW
`CriticalCase.CD.Rooting.ae_ae_rootedField_isLocalWeylModel`, ID `CriticalCase.CD.Rooting.exists_rootSampler` and RID2
`CriticalCase.CD.Main.rootedLocalBound_crit_of` applied to FS, RLW, ID and `Final.critRootCont_of_steps` (RCB; the FINAL report's fallback 1) (the probe's `-- STEP` statements of `planning/drafts/PLAN-CD-ENDGAME/Probe.lean`).
Text from `planning/drafts/P-CD-E-FINAL/Impl.lean.in`. Its statement is the frozen anchor's statement
(`CriticalCase/Frozen/CD/Theorem12Crit.lean`), byte for byte.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric ProbabilityTheory
open scoped ENNReal NNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.CD.Assembly

open ConformalDimension HigherDimLQGMetric

/-- **The implementation of `CriticalCase.CD.theorem12_crit`** (plug-in of `theorem12_crit_impl_of`). -/
theorem theorem12_crit_impl :
    ∀ (d : ℕ) (ξ : ℝ), 2 ≤ d → 0 < ξ →
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      (∀ᵐ ω ∂P, confDim (D (h ω)).Space = d) ∧
      ∀ p : ℝ, (d : ℝ) < p → ∀ᵐ ω ∂P, ∃ δ : MetricOn (D (h ω)).Space,
        IsQuasisymmetric δ.pt ∧ μH[p] (univ : Set δ.Space) = 0 :=
  theorem12_crit_impl_of @CriticalCase.CD.Rooting.lintegral_rooting_crit_field
    @CriticalCase.CD.Rooting.ae_ae_rootedField_isLocalWeylModel @CriticalCase.CD.Rooting.exists_rootSampler
    (CriticalCase.CD.Main.rootedLocalBound_crit_of @CriticalCase.CD.Rooting.lintegral_rooting_crit_field
      @CriticalCase.CD.Rooting.ae_ae_rootedField_isLocalWeylModel @CriticalCase.CD.Rooting.exists_rootSampler
      (Final.critRootCont_of_steps @CriticalCase.CD.Rooting.lintegral_rooting_crit_field
        @CriticalCase.CD.Rooting.exists_rootSampler))

end CriticalCase.CD.Assembly
