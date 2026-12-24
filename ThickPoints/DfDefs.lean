import Mathlib

/-!
# Statements of the steps D5 and D6 (mass distribution, covering bound)

The statements are those of `SkelRT5.lean`.
-/

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace ThickPoints.Df

abbrev Sp (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- **D5.** Mass distribution principle along dyadic radii. -/
def StD5 : Prop := ∀ (d : ℕ) (μ : Measure (Sp d)) (s : ℝ), 0 < s → ∀ A : Set (Sp d), μ A ≠ 0 →
  (∀ x ∈ A, ∀ᶠ n : ℕ in atTop, μ (Metric.ball x ((1 / 2 : ℝ) ^ n)) ≤ ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ s)) → ENNReal.ofReal s ≤ dimH A

/-- **D6.** Covering bound along dyadic radii. -/
def StD6 : Prop := ∀ (d : ℕ) (s C : ℝ), 0 < s → 0 < C → ∀ (F : ℕ → Finset (Sp d)),
  Summable (fun n => ((F n).card : ℝ) * ((1 / 2 : ℝ) ^ n) ^ s) →
  ∀ A : Set (Sp d), (∀ x ∈ A, ∀ᶠ n : ℕ in atTop, ∃ c ∈ F n, dist x c ≤ C * (1 / 2 : ℝ) ^ n) → dimH A ≤ ENNReal.ofReal s

end ThickPoints.Df
