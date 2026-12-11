import PositiveQMetric.Field.LFPP

/-!
# SV-03.11: literal extended internal-distance laws

These adapters preserve the empty-path value infinity. The zero-diagonal
assertion includes its necessary domain membership premise; the triangle
inequality applies without path-existence or connectivity assumptions.
Source: Proposition 3.3, text lines 794–847.
-/

noncomputable section

open scoped ENNReal

namespace PositiveQMetric

open Set HigherDimLFPP

variable {d : ℕ}

/-- A constant admissible path has zero length. -/
theorem weightedDistanceIn_self (ξ : ℝ) (φ : Space d → ℝ)
    {U : Set (Space d)} {x : Space d} (hx : x ∈ U) :
    weightedDistanceIn ξ φ U x x = 0 := HigherDimLQGMetric.fieldDistIn_self hx

/-- Reverse admissible paths, retaining infinity when no path exists. -/
theorem weightedDistanceIn_comm (ξ : ℝ) {φ : Space d → ℝ} (hφ : Continuous φ)
    (U : Set (Space d)) (x y : Space d) :
    weightedDistanceIn ξ φ U x y = weightedDistanceIn ξ φ U y x := by
  by_cases hj : PcwJoined U x y
  · rw [weightedDistanceIn_eq_ofReal ξ hφ hj,
      weightedDistanceIn_eq_ofReal ξ hφ hj.symm, lfppDistOn_comm]
  · have hj' : ¬ PcwJoined U y x := fun h => hj h.symm
    rw [weightedDistanceIn_eq_top ξ φ hj, weightedDistanceIn_eq_top ξ φ hj']

/-- Finite paths concatenate; if either subpath family is empty, the
extended triangle inequality follows from its infinite right-hand side. -/
theorem weightedDistanceIn_triangle (ξ : ℝ) {φ : Space d → ℝ} (hφ : Continuous φ)
    (U : Set (Space d)) (x y z : Space d) :
    weightedDistanceIn ξ φ U x z ≤ weightedDistanceIn ξ φ U x y + weightedDistanceIn ξ φ U y z :=
  HigherDimLQGMetric.fieldDistIn_triangle hφ x y z

/-- Symmetry of the existing library diagonal adapter, used only internally
when invoking generic metric algebra on the entire ambient carrier. -/
theorem diagPatch_comm {D : Space d → Space d → ℝ≥0∞}
    (hsym : ∀ x y, D x y = D y x) (x y : Space d) :
    HigherDimLQGMetric.diagPatch D x y = HigherDimLQGMetric.diagPatch D y x := by
  by_cases h : x = y
  · subst y
    rfl
  · simp only [HigherDimLQGMetric.diagPatch, h, Ne.symm h, ite_false, hsym]

end PositiveQMetric
