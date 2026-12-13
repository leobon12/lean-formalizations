import CriticalCase.CD.Radial.Durations
import CriticalCase.CD.Radial.StationaryPlug

/-!
# R5, unconditional

The R5 plan headline `lintegral_prod_duration_rpow_le_crit` (physical durations (4.1); card R5 of `planning/PACKETS-CD.md`,
verbatim) and `eq41_crit`, from the conditional theorems of P-CD-R5 with R2d's landed headline `map_uShift_critLaw`
(PLUG-9, `StationaryPlug.lean`), fed in the form used in `BuffersPlug.lean`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

namespace CriticalCase.CD.Radial

open ConformalDimension ConformalDimension.Radial HigherDimLQGMetric

variable {d : ℕ} {ξ : ℝ} {μG : Measure (DistRd d)}
variable [NeZero d]

/-- R5 headline: physical durations (4.1) at `a = 0`. -/
theorem lintegral_prod_duration_rpow_le_crit (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG)
    {b g₀ : ℝ} (hb : 0 < b) (hb2 : b < 1 / 2) (hg₀ : 0 < g₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (bi ci : ℕ → ℝ), (∀ i < n, bi i ≤ ci i) →
      (∀ i, i + 1 < n → ci i + g₀ ≤ bi (i + 1)) →
      ∫⁻ ω, ∏ i ∈ Finset.range n, ENNReal.ofReal ((1 + (tClock ξ 0 ω (ci i) - tClock ξ 0 ω (bi i))) ^ b)
          ∂(critLaw d ξ μG) ≤
        ∏ i ∈ Finset.range n, ENNReal.ofReal (C * (1 + (ci i - bi i)) ^ (2 * b)) :=
  lintegral_prod_duration_rpow_le_crit_of (@fun _ _ _ _ hξ' _ hG' u => map_uShift_critLaw hξ' hG' u) hξ hG hb hb2 hg₀

/-- Node `cd.lem.4.1#eq4.1` (closure follows the route ruling GCR-B6). -/
theorem eq41_crit (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) :
    ∃ b : ℝ, 0 < b ∧ b < 1 / 2 ∧ ∀ c₀ c₁ : ℝ, 0 < c₀ → 0 < c₁ → ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 ≤ C ∧
      ∀ (m : ℕ) (x y A : Fin m → ℝ), 1 ≤ m → (∀ i, x i ≤ y i) → (∀ i, y i - x i ≤ c₀ * A i) →
        (∀ i, A₀ ≤ A i) →
        (Pairwise fun i j => Disjoint (Ioo (x i - c₁ * A i) (y i + c₁ * A i))
          (Ioo (x j - c₁ * A j) (y j + c₁ * A j))) →
        ∫⁻ ω, ∏ i, ENNReal.ofReal ((1 + (tClock ξ 0 ω (y i) - tClock ξ 0 ω (x i))) ^ b) ∂(critLaw d ξ μG) ≤
          ENNReal.ofReal (C ^ m * ∏ i, (1 + A i) ^ (2 * b)) :=
  eq41_crit_of (@fun _ _ _ _ hξ' _ hG' u => map_uShift_critLaw hξ' hG' u) hξ hG

end CriticalCase.CD.Radial
