import Mathlib

/-!
# Step G2: adapted Gaussian decomposition with a reflection. Words and statement, as in `SkelRT2.lean`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace ThickPoints.Gb

/-- The truncation `z ↦ z 1_{|z| ≤ A}`. -/
def cut (A z : ℝ) : ℝ := if |z| ≤ A then z else 0

/-- `s` and `s'` agree before step `k`. -/
def AgreeBefore {n : ℕ} {J S : Type} (k : ℕ) (s s' : Fin n → J → S) : Prop := ∀ i : Fin n, i.1 < k → s i = s' i

/-- G2: a Gaussian vector `N(0,C)` made from adapted directions, with a measure-preserving reflection which fixes the truncated coefficients. -/
def StG2 : Prop :=
  ∀ (n : ℕ) (J X S : Type) [Fintype J] [Fintype X] [DecidableEq X] [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S] (A : ℝ) (q : ℝ → S) (C : Matrix X X ℝ)
    (F : Fin n → J → (Fin n → J → S) → X → ℝ), 0 ≤ A → Measurable q → C.IsSymm →
    (∀ k j s s', AgreeBefore k.1 s s' → F k j s = F k j s') →
    (∀ s (a : X → ℝ), ∑ k, ∑ j, (∑ x, a x * F k j s x) ^ 2 ≤ ∑ x, ∑ y, a x * a y * C x y) →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : Ω → Fin n → J → ℝ) (H : Ω → X → ℝ) (ι : Ω → Ω),
      IsProbabilityMeasure P ∧ Measurable Z ∧ Measurable H ∧ MeasurePreserving ι P P ∧
      P.map Z = Measure.pi (fun _ => Measure.pi fun _ => gaussianReal 0 1) ∧
      P.map (fun ω => WithLp.toLp 2 (H ω)) = multivariateGaussian 0 C ∧
      (∀ ω k j, cut A (Z (ι ω) k j) = cut A (Z ω k j)) ∧
      ∀ ω x, H (ι ω) x + H ω x = 2 * ∑ k, ∑ j, cut A (Z ω k j) * F k j (fun k j => q (cut A (Z ω k j))) x

end ThickPoints.Gb
