import ConformalDimension.Frozen.ConfDim
import ConformalDimension.Main.Final

/-!
# Provider of `ConformalDimension.corollary13_planar`

Restates the frozen anchor verbatim and proves it by `corollary13_planar_of_theorem12` (planar weak ⇒ strong + transport, PD1/PD4) applied to `theorem12_final`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ConformalDimension

open HigherDimLQGMetric

/-- Provider of `corollary13_planar` (exact statement of the frozen anchor). -/
theorem corollary13_planar_impl :
    ∀ γ : ℝ, 0 < γ → γ < 2 →
    ∀ (D : LQGMetric.DistC → LQGMetric.ContMetric) (c : ℝ → ℝ), LQGMetric.IsWeakLQGMetric γ D c →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → LQGMetric.DistC), LQGMetric.IsWholePlaneGFF h P →
      ∀ᵐ ω ∂P, confDim (D (h ω)).Space = 2 :=
  corollary13_planar_of_theorem12 theorem12_final

end ConformalDimension
