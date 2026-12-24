import OddDimQuantumCones.ShMain
import OddDimQuantumCones.ShInputs

/-!
# Theorem 7.1: sharp regularity

`sharpRegularity` is the theorem for the moving average of a Brownian motion, `theorem71` the theorem for the radial process of
the field.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open GMCTilings

namespace OddDimQuantumCones.Sh

/-- Theorem 7.1 for the moving average of a two-sided Brownian motion. -/
theorem sharpRegularity (m : ℕ) (hm : 1 ≤ m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : Ω → C(ℝ, ℝ)} (hB : IsBMPath B P) :
    (∀ᵐ ω ∂P, ContDiff ℝ ((m - 1 : ℕ) : WithTop ℕ∞) (maPath (2 * m + 1) (B ω)) ∧
      ∀ α ∈ Ioo (0 : ℝ) 1, ∀ T : ℝ, ∃ C : ℝ, ∀ s ∈ Icc (-T) T, ∀ t ∈ Icc (-T) T,
        |topDeriv m B s ω - topDeriv m B t ω| ≤ C * |s - t| ^ α) ∧
    (∃ c C r₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < r₀ ∧ r₀ < 1 ∧ ∀ t r : ℝ, r ≠ 0 → |r| ≤ r₀ →
      MemLp (fun ω => topDeriv m B (t + r) ω - topDeriv m B t ω) 2 P ∧
      c * (r ^ 2 * Real.log (1 / |r|)) ≤ ∫ ω, (topDeriv m B (t + r) ω - topDeriv m B t ω) ^ 2 ∂P ∧
      ∫ ω, (topDeriv m B (t + r) ω - topDeriv m B t ω) ^ 2 ∂P ≤ C * (r ^ 2 * Real.log (1 / |r|))) ∧
    (∀ t : ℝ, ¬ ∃ L : Ω → ℝ, MemLp L 2 P ∧
      Tendsto (fun r => ∫ ω, ((topDeriv m B (t + r) ω - topDeriv m B t ω) / r - L ω) ^ 2 ∂P) (𝓝[≠] 0) (𝓝 0)) :=
  sharpRegularity_of hm (derivInput hm) (holderInput hm) hB

open HigherDimLQGMetric

/-- **Theorem 7.1**: regularity of the radial process, variance of the increments of its top derivative, and no further
mean-square derivative. -/
theorem theorem71 (d m : ℕ) (hdm : d = 2 * m + 1) (hd : 3 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hh : IsNormalizedLGF h P) :
    ∃ X : Ω → ℝ → ℝ,
      (∀ t : ℝ, ∀ᵐ ω ∂P, X ω t = sphereAvg (h ω) (Real.exp (-t)) 0) ∧
      (∀ ω, ContDiff ℝ ((m - 1 : ℕ) : WithTop ℕ∞) (X ω) ∧
        ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ T : ℝ, ∃ C : ℝ, ∀ s ∈ Set.Icc (-T) T, ∀ t ∈ Set.Icc (-T) T,
          |iteratedDeriv (m - 1) (X ω) s - iteratedDeriv (m - 1) (X ω) t| ≤ C * |s - t| ^ α) ∧
      (∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ ∀ t r : ℝ, r ≠ 0 → |r| < δ →
        c * (r ^ 2 * Real.log (1 / |r|)) ≤
            ∫ ω, (iteratedDeriv (m - 1) (X ω) (t + r) - iteratedDeriv (m - 1) (X ω) t) ^ 2 ∂P ∧
          ∫ ω, (iteratedDeriv (m - 1) (X ω) (t + r) - iteratedDeriv (m - 1) (X ω) t) ^ 2 ∂P ≤
            C * (r ^ 2 * Real.log (1 / |r|))) ∧
      ∀ t : ℝ, ¬ ∃ Z : Ω → ℝ, MemLp Z 2 P ∧
        Tendsto (fun r : ℝ => eLpNorm (fun ω =>
            (iteratedDeriv (m - 1) (X ω) (t + r) - iteratedDeriv (m - 1) (X ω) t) / r - Z ω) 2 P)
          (𝓝[≠] 0) (𝓝 0) :=
  theorem71_of d m hdm hd (derivInput (by omega)) (holderInput (by omega)) hh

end OddDimQuantumCones.Sh
