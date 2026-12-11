import ConformalDimension.Frozen.ConfDim
import ConformalDimension.Main.Final

/-!
# Provider of `ConformalDimension.theorem12`

Restates the frozen anchor verbatim and proves it by the whole chain of `ConformalDimension.Main.Final` (`theorem12_final`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal
open HigherDimLQGMetric

namespace ConformalDimension

open HigherDimLQGMetric

/-- Provider of `theorem12` (exact statement of the frozen anchor). -/
theorem theorem12_impl :
    ∀ (d : ℕ) (γ ξ : ℝ), 2 ≤ d → 0 < γ → γ < Real.sqrt (2 * d) → 0 < ξ →
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      (∀ᵐ ω ∂P, confDim (D (h ω)).Space = d) ∧
      ∀ p : ℝ, (d : ℝ) < p → ∀ᵐ ω ∂P, ∃ δ : MetricOn (D (h ω)).Space,
        IsQuasisymmetric δ.pt ∧ μH[p] (univ : Set δ.Space) = 0 :=
  theorem12_final

end ConformalDimension
