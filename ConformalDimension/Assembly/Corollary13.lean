import ConformalDimension.Frozen.ConfDim
import ConformalDimension.Main.Final

/-!
# Provider of `ConformalDimension.corollary13`

Restates the frozen anchor verbatim and proves it by `corollary13_of_theorem12` (PD1's weak ⇒ strong for d ≥ 3) applied to `theorem12_final`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal
open HigherDimLQGMetric

namespace ConformalDimension

open HigherDimLQGMetric

/-- Provider of `corollary13` (exact statement of the frozen anchor). -/
theorem corollary13_impl :
    ∀ (d : ℕ) (ξ : ℝ), 3 ≤ d → 0 < ξ → Real.sqrt (2 * d) < distExp d ξ →
    ∀ (D : DistRd d → ContMetric d) (c : ℝ → ℝ), IsWeakExpMetric d ξ D c →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∀ᵐ ω ∂P, confDim (D (h ω)).Space = d :=
  corollary13_of_theorem12 theorem12_final

end ConformalDimension
