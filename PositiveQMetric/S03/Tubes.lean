import PositiveQMetric.S03.Inputs
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The literal polynomial maximum-norm tubes

SV-03.9–11, paper Proposition 3.3 / (3.5), text lines 794–847.
Euclidean path speeds are unchanged. Only distance to the inspected set uses
the maximum norm, through the usual finite product of copies of `ℝ`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace PositiveQMetric

/-- Coordinates as a finite product, whose norm is the maximum norm. -/
abbrev maxCoordinates (d : ℕ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)

/-- The maximum-norm distance `max_i |x_i-y_i|`. -/
def maxDistance {d : ℕ} (x y : Space d) : ℝ :=
  dist (maxCoordinates d x) (maxCoordinates d y)

theorem maxDistance_le_iff {d : ℕ} {x y : Space d} {R : ℝ} (hR : 0 ≤ R) :
    maxDistance x y ≤ R ↔ ∀ i, |x i - y i| ≤ R := by
  simp only [maxDistance, dist_pi_le_iff hR, Real.dist_eq]
  rfl

/-- `T_m^A(S)`: the closed maximum-norm tube of radius `A(1+m)²2⁻ᵐ`.
The extended infimum also gives the correct empty-set convention. -/
def tube {d : ℕ} (A : ℝ) (m : ℕ) (S : Set (Space d)) : Set (Space d) :=
  {x | 0 ≤ A ∧ maxCoordinates d x ∈
    Metric.cthickening (A * (1 + m : ℝ) ^ 2 * rscale m) (maxCoordinates d '' S)}

theorem subset_tube {d : ℕ} (A : ℝ) (hA : 0 ≤ A) (m : ℕ) (S : Set (Space d)) :
    S ⊆ tube A m S := by
  intro x hx
  exact ⟨hA, Metric.self_subset_cthickening _ (mem_image_of_mem _ hx)⟩

theorem isCompact_tube {d : ℕ} (A : ℝ) (m : ℕ) {S : Set (Space d)}
    (hS : Bornology.IsBounded S) : IsCompact (tube A m S) := by
  have hb : Bornology.IsBounded (maxCoordinates d '' S) :=
    (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin d => ℝ)).isBounded_image hS
  have hc : IsCompact (Metric.cthickening (A * (1 + m : ℝ) ^ 2 * rscale m)
      (maxCoordinates d '' S)) :=
    Metric.isCompact_of_isClosed_isBounded Metric.isClosed_cthickening hb.cthickening
  have hp := (maxCoordinates d).toHomeomorph.isCompact_preimage.mpr hc
  by_cases hA : 0 ≤ A
  · have heq : tube A m S = maxCoordinates d ⁻¹'
        Metric.cthickening (A * (1 + m : ℝ) ^ 2 * rscale m) (maxCoordinates d '' S) := by
      ext x
      simp only [tube, mem_ofPred_eq, mem_preimage, hA, true_and]
    rw [heq]
    exact hp
  · simp only [tube, hA, false_and, setOf_false, isCompact_empty]

theorem cbox_subset_tube {d : ℕ} {A : ℝ} {m : ℕ} {S : Set (Space d)}
    (hA : 0 ≤ A) {x : Space d} (hx : x ∈ S) {R : ℝ}
    (hR : R ≤ A * (1 + m : ℝ) ^ 2 * rscale m) :
    HigherDimLFPP.DGZ.cbox x R ⊆ tube A m S := by
  intro y hy
  refine ⟨hA, ?_⟩
  apply Metric.mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem _ hx)
  apply (maxDistance_le_iff (by have := (rscale_pos m).le; positivity)).mpr
  intro i
  exact (hy i).trans hR

/-- The finite supremum used in (3.5), on its nonempty compact source domain. -/
def tubeSup {d : ℕ} (f : C(Space d, ℝ)) (A : ℝ) (m : ℕ)
    (S : Set (Space d)) : ℝ := sSup (f '' tube A m S)

theorem le_tubeSup {d : ℕ} (f : C(Space d, ℝ)) (A : ℝ) (m : ℕ)
    {S : Set (Space d)} (hS : Bornology.IsBounded S) {x : Space d}
    (hx : x ∈ tube A m S) : f x ≤ tubeSup f A m S := by
  exact le_csSup ((isCompact_tube A m hS).image f.continuous).bddAbove
    (mem_image_of_mem _ hx)

end PositiveQMetric
