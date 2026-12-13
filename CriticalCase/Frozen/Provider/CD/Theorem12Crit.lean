import CriticalCase.CD.Assembly.FinalPlug

/-!
# Provider of `CriticalCase.CD.theorem12_crit` (reserved at the statement freeze)

Implementation module of the frozen anchor `CriticalCase.Frozen.CD.Theorem12Crit` (`CriticalCase/Frozen/CD/Theorem12Crit.lean`).
Export: `CriticalCase.Provider.CD.theorem12_crit`, with exactly the anchor's statement, proved by
`CriticalCase.CD.Assembly.theorem12_crit_impl` (packet P-CD-E-FINAL, `planning/PLAN-CD-ENDGAME.md`, ruling CR28). It never imports
the anchor module. While the anchor is DRAFT_SORRY, no module other than the anchor imports this module (quarantine).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace CriticalCase.Provider.CD

open ConformalDimension HigherDimLQGMetric

/-- **Theorem 1.2** (critical case γ = √(2d), every `d ≥ 2`): the frozen anchor's statement. -/
theorem theorem12_crit :
    ∀ (d : ℕ) (ξ : ℝ), 2 ≤ d → 0 < ξ →
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      (∀ᵐ ω ∂P, confDim (D (h ω)).Space = d) ∧
      ∀ p : ℝ, (d : ℝ) < p → ∀ᵐ ω ∂P, ∃ δ : MetricOn (D (h ω)).Space,
        IsQuasisymmetric δ.pt ∧ μH[p] (univ : Set δ.Space) = 0 :=
  CriticalCase.CD.Assembly.theorem12_crit_impl

end CriticalCase.Provider.CD
