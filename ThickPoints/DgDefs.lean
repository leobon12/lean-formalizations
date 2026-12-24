import LBMHigherDim.GMC.Moments.FieldFacts

/-!
# Statements of the steps D8 and D9 (small balls of a random measure; local dimension of the chaos)

The statements are those of `SkelRT5.lean`. Proved in `ThickPoints.DgBalls` and `ThickPoints.DgMain`.
-/

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace ThickPoints.Dg

/-- The Euclidean space of dimension `d`. -/
abbrev Sp (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- **D8.** A random measure with `E μ(B(z,r))^{1+p} ≤ K r^ξ` and `d + p s < ξ`: almost surely, at
`μ`-almost every `x`, `μ(B(x,2^{-n})) ≤ 2^{-ns}` for all large `n`. -/
def StD8 : Prop := ∀ (d : ℕ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (μ : Ω → Measure (Sp d)) (p s ξ : ℝ), 0 < p →
  d + p * s < ξ → 
  (∀ R : ℝ, ∃ K : ℝ, ∀ z : Sp d, ‖z‖ ≤ R → ∀ r, 0 < r → r ≤ 1 → AEMeasurable (fun ω => μ ω (Metric.ball z r)) P ∧
      ∫⁻ ω, μ ω (Metric.ball z r) ^ (1 + p) ∂P ≤ ENNReal.ofReal (K * r ^ ξ)) →
  ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ ω), ∀ᶠ n : ℕ in atTop, μ ω (Metric.ball x ((1 / 2 : ℝ) ^ n)) ≤ ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ s)

/-- **D9.** The chaos of parameter `b` has local dimension at least `d - b²/2` at almost all of its points. -/
def StD9 : Prop := ∀ (d : ℕ), 2 ≤ d → ∀ b : ℝ, 0 < b → b < √(2 * d) →
  ∀ᵐ g ∂(HigherDimLQGMetric.normLGFLaw d), ∀ s : ℝ, s < d - b ^ 2 / 2 → ∀ᵐ x ∂(LBMHigherDim.canonGMC b g), ∀ᶠ n : ℕ in atTop,
    LBMHigherDim.canonGMC b g (Metric.ball x ((1 / 2 : ℝ) ^ n)) ≤ ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ s)

end ThickPoints.Dg
