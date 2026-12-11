import BouRabeeGwynne.BrownianBoundaryOscillation
import ParameterizedWalk.Brownian.SpeedTwo

/-!
# The oscillation of Brownian motion near the boundary (Paper Lemma 7.4)

Blueprint W4 §7, Lemma 7.4: the import from the BouRabeeGwynne library, transferred to the Brownian motion `B = startAt x` of speed `2`.
From a start in `U`, the time `σ^θ = inf {t : d(B_t, ∂U) ≤ θ}` is the exit time of `innerDomain U θ`, and `S^θ` is the exit time of
`thickening θ U`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Metric
open scoped ENNReal NNReal

open BouRabeeGwynne

namespace ParameterizedWalk

variable {d : ℕ}

/-- The set of `ω` on which `B = startAt x ω` oscillates by more than `η` between the exit times of `inner` and of `outer`. -/
def speedTwoOscillationEvent (inner outer : Set (Euc d)) (x : Euc d) (η : ℝ) : Set (BrownianPath d) :=
  {ω | ∃ s ∈ Icc (pathExitTime inner (startAt x ω)).toNNReal (pathExitTime outer (startAt x ω)).toNNReal,
    ∃ t ∈ Icc (pathExitTime inner (startAt x ω)).toNNReal (pathExitTime outer (startAt x ω)).toNNReal,
      η < dist (startAt x ω s) (startAt x ω t)}

/-- Paper Lemma 7.4, (7.7): for a bounded open set `U` with Lipschitz boundary and `η, ε > 0`, there is `a > 0` such that for all
`θ₁, θ₂ ∈ (0, a]` (the paper has `θ₁ = θ₂`) and all `x ∈ U`, with probability at least `1 - ε` the Brownian motion from `x` oscillates
by at most `η` between its exit time from `innerDomain U θ₁` and its exit time from `thickening θ₂ U`. -/
theorem uniform_speedTwo_boundary_oscillation (hd : 1 ≤ d) {U : Set (Euc d)} (hL : HasLipschitzBoundary U) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ a > 0, ∀ θ₁ : ℝ, 0 < θ₁ → θ₁ ≤ a → ∀ θ₂ : ℝ, 0 < θ₂ → θ₂ ≤ a → ∀ x ∈ U,
      euclideanWienerLaw d (speedTwoOscillationEvent (innerDomain U θ₁) (thickening θ₂ U) x η) ≤ ENNReal.ofReal ε := by
  obtain ⟨a, ha, h⟩ := hL.uniform_brownian_boundary_oscillation hd hU hUb (euclideanWienerLaw d)
    (isStandardBrownianLaw_euclideanWienerLaw d) hη hε
  refine ⟨a, ha, fun θ₁ h₁ h₁a θ₂ h₂ h₂a x hx => le_trans (measure_mono ?_) (h θ₁ h₁ h₁a θ₂ h₂ h₂a x hx)⟩
  rintro ω ⟨s, hs, t, ht, hst⟩
  have hmem : ∀ r ∈ Icc (pathExitTime (innerDomain U θ₁) (startAt x ω)).toNNReal
      (pathExitTime (thickening θ₂ U) (startAt x ω)).toNNReal,
      2 * r ∈ Icc (continuousExitTime (innerDomain U θ₁) x ω).toNNReal
        (continuousExitTime (thickening θ₂ U) x ω).toNNReal := by
    intro r hr
    rw [← pathExitTime_startAt, ← pathExitTime_startAt, toNNReal_two_mul, toNNReal_two_mul]
    exact ⟨mul_le_mul_right hr.1 _, mul_le_mul_right hr.2 _⟩
  exact ⟨2 * s, hmem s hs, 2 * t, hmem t ht, by simpa using hst⟩

end ParameterizedWalk
