import CriticalCase.MK.Assembly.Theorem11CritPlug

/-!
# Provider of `CriticalCase.MK.theorem11_crit` (reserved at the statement freeze)

Implementation module of the frozen anchor `CriticalCase.Frozen.MK.Theorem11Crit` (`CriticalCase/Frozen/MK/Theorem11Crit.lean`).
Export: `CriticalCase.Provider.MK.theorem11_crit`, with exactly the anchor's statement, proved by
`CriticalCase.MK.Assembly.theorem11_crit_impl` (packet FIN, `planning/PACKETS-MK.md` §4.3). It never imports the anchor
module. While the anchor is DRAFT_SORRY, no module other than the anchor imports this module (quarantine).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace CriticalCase.Provider.MK

open MinkowskiContent HigherDimLQGMetric
open HigherDimLFPP (Rd WN IsWhiteNoise)

/-- **Theorem 1.1** (critical case γ = √(2d), every `d ≥ 2`, white-noise form): the frozen anchor's statement. -/
theorem theorem11_crit :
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
  CriticalCase.MK.Assembly.theorem11_crit_impl

end CriticalCase.Provider.MK
