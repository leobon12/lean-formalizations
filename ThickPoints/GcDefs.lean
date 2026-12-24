import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Steps G3 and G4: small balls of adapted sums; the rounded truncated Gaussian (statements)

The statements are those of `SkelRT2.lean`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace ThickPoints.Gc

/-- The truncation `z ↦ z 1_{|z| ≤ A}`. -/
def cut (A z : ℝ) : ℝ := if |z| ≤ A then z else 0

/-- The truncated Gaussian rounded to `(A/m)ℤ`. -/
def rounded (A : ℝ) (m : ℕ) (z : ℝ) : ℝ := A / m * ⌊m * cut A z / A⌋

/-- `s` and `s'` agree before step `k`. -/
def AgreeBefore {n : ℕ} {J S : Type} (k : ℕ) (s s' : Fin n → J → S) : Prop := ∀ i : Fin n, i.1 < k → s i = s' i

/-- G3: small balls of adapted sums. -/
def StG3 : Prop :=
  ∀ (n : ℕ) (J S : Type) [Fintype J] [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S] (v : S → ℝ) (ν : Measure S) [IsProbabilityMeasure ν] (δ p : ℝ)
    (w : Fin n → J → (Fin n → J → S) → ℝ), 0 ≤ δ → 0 < p → p ≤ 1 → (∀ c : ℝ, ν.real {s | |v s - c| ≤ δ} ≤ p) →
    (∀ k j s s', AgreeBefore k.1 s s' → w k j s = w k j s') → (∀ k s, ∃ j, w k j s = 1) →
    (Measure.pi fun _ : Fin n => Measure.pi fun _ : J => ν).real {s | ∑ k, (∑ j, v (s k j) * w k j s) ^ 2 < δ ^ 2 * n / 2} ≤ (2 * √p) ^ n

/-- G4: small balls of the rounded truncated Gaussian. -/
def StG4 : Prop :=
  (∀ (A : ℝ) (m : ℕ) (z : ℝ), 0 < A → 1 ≤ m → |rounded A m z| ≤ A ∧ |rounded A m z - cut A z| ≤ A / m) ∧
  (∀ (A : ℝ) (m : ℕ), 0 < A → 1 ≤ m → (range (rounded A m)).Finite ∧ Measurable (rounded A m)) ∧
  ∀ p : ℝ, 0 < p → ∃ (A δ : ℝ) (m₀ : ℕ), 1 ≤ A ∧ 0 < δ ∧ 1 ≤ m₀ ∧ ∀ m ≥ m₀, ∀ c : ℝ, (gaussianReal 0 1).real {z | |rounded A m z - c| ≤ δ} ≤ p

end ThickPoints.Gc
