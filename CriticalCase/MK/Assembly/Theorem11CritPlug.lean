import CriticalCase.MK.Assembly.Theorem11Crit
import CriticalCase.MK.Crit.Lemma81Plug
import CriticalCase.MK.Crit.FracPlug
import CriticalCase.MK.CoarseOcc.BOcc
import CriticalCase.Chaos.LimitPlug

/-!
# FIN, unconditional: the implementation of `CriticalCase.MK.theorem11_crit`

`theorem11_crit_impl` is `theorem11_crit_impl_of` (packet FIN, `CriticalCase/MK/Assembly/Theorem11Crit.lean`) with its four
predecessor headlines supplied: CH-EX `exists_critMeasure` (PLUG-6), CO0 `bOccAt_crit`, P92C `bTollStatement_crit` (PLUG-13) and
TT-2 `lintegral_cubeExcess_rpow_le_frac` (PLUG-11). Text from `planning/drafts/P-MK-FIN/Impl.lean.in`. Its statement is the frozen
anchor's statement (`CriticalCase/Frozen/MK/Theorem11Crit.lean`), byte for byte.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.MK.Assembly

open MinkowskiContent HigherDimLQGMetric

/-- **The implementation of `CriticalCase.MK.theorem11_crit`** (plug-in of `theorem11_crit_impl_of`). -/
theorem theorem11_crit_impl :
    ∀ (d : ℕ) [NeZero d] (γ ξ : ℝ), 2 ≤ d → γ = Real.sqrt (2 * d) → 0 < ξ →
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D →
    ∃ c : ℝ, 0 < c ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
      ∀ᵐ ω ∂P, ∃ M : Measure (Rd d), IsLocallyFiniteMeasure M ∧
        (∀ φ : Rd d → ℝ, Continuous φ → HasCompactSupport φ →
          Tendsto (fun t : ℝ => ∫ x, φ x * ((γ * t - ConformalDimension.Chaos.bandField P W t x ω) *
              Real.exp (γ * ConformalDimension.Chaos.bandField P W t x ω - d * t)))
            atTop (𝓝 (∫ x, φ x ∂M))) ∧
        ∀ f : C(Rd d, ℝ), ∀ A : Set (Rd d), Bornology.IsBounded A → MeasurableSet A →
          M.withDensity (fun x => ENNReal.ofReal (Real.exp (γ * (Field.couplingF P W ω x + f x)))) (frontier A) = 0 →
          Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ (γ / ξ)) *
              (coverNum (D (addFun (ConformalDimension.Chaos.hbar P W ω) f)) ε A : ℝ≥0∞))
            (𝓝[>] 0) (𝓝 (ENNReal.ofReal c *
              M.withDensity (fun x => ENNReal.ofReal (Real.exp (γ * (Field.couplingF P W ω x + f x)))) A)) ∧
          Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ (γ / ξ)) *
              (openCoverNum (D (addFun (ConformalDimension.Chaos.hbar P W ω) f)) ε A : ℝ≥0∞))
            (𝓝[>] 0) (𝓝 (ENNReal.ofReal c *
              M.withDensity (fun x => ENNReal.ofReal (Real.exp (γ * (Field.couplingF P W ω x + f x)))) A)) :=
  theorem11_crit_impl_of CriticalCase.Chaos.exists_critMeasure CriticalCase.MK.Crit.bOccAt_crit
    CriticalCase.MK.Crit.bTollStatement_crit CriticalCase.MK.Crit.lintegral_cubeExcess_rpow_le_frac

end CriticalCase.MK.Assembly
