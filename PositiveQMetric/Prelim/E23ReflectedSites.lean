import PositiveQMetric.Prelim.E23SparseSites
import PositiveQMetric.Prelim.E23OrthantGeometry

/-! Lemma 2.8 for labels reflected from a fixed orthant. -/

open MeasureTheory HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open scoped ENNReal

namespace PositiveQMetric

/-- The finite-range counting bound survives coordinatewise orthant folding,
even though the reflected labels can have arbitrarily distant identical copies. -/
theorem e23_reflected_bad_sites {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (bad : Zd d → Set Ω) (R : ℕ)
    (hind : ProductBound μ bad R)
    (hbad : ∀ x, μ (bad x) ≤
      ((2 * (3 : ℝ≥0∞) ^ d)⁻¹) ^ ((R + 1) ^ d))
    (A : Finset (Zd d)) (m : ℕ) :
    μ {ω | ∃ S : Set (Zd d), ConnIn S SAdj ∧
      (∀ y ∈ S, ω ∈ bad (fun i => |y i|)) ∧
      (∃ z ∈ S, z ∈ A) ∧ ∃ y ∈ S, ∃ y' ∈ S, ¬ WithinInf (4 * (m : ℤ)) y y'} ≤
      (A.card : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ m := by
  classical
  let fold : Zd d → Zd d := fun x i => |x i|
  have hadj : ∀ x y : Zd d, SAdj x y → fold x = fold y ∨ SAdj (fold x) (fold y) := by
    intro x y hxy
    by_cases he : fold x = fold y
    · exact Or.inl he
    · exact Or.inr ⟨he, fun i =>
        (abs_abs_sub_abs_le_abs_sub (x i) (y i)).trans (hxy.2 i)⟩
  have hsub : {ω | ∃ S : Set (Zd d), ConnIn S SAdj ∧
      (∀ y ∈ S, ω ∈ bad (fold y)) ∧
      (∃ z ∈ S, z ∈ A) ∧ ∃ y ∈ S, ∃ y' ∈ S, ¬ WithinInf (4 * (m : ℤ)) y y'} ⊆
      {ω | ∃ T : Set (Zd d), ConnIn T SAdj ∧ (∀ y ∈ T, ω ∈ bad y) ∧
      (∃ z ∈ T, z ∈ A.image fold) ∧
      ∃ y ∈ T, ∃ y' ∈ T, ¬ WithinInf (2 * (m : ℤ)) y y'} := by
    rintro ω ⟨S, hconn, hS, ⟨z, hzS, hzA⟩, y, hy, y', hy', hfar⟩
    refine ⟨fold '' S, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
      exact reflTransGen_stepIn_map fold (fun x hx => Set.mem_image_of_mem _ hx)
        hadj (hconn x hx x' hx')
    · rintro _ ⟨x, hx, rfl⟩
      exact hS x hx
    · exact ⟨fold z, Set.mem_image_of_mem _ hzS, Finset.mem_image_of_mem _ hzA⟩
    · by_contra h
      push Not at h
      have hfold : ∀ x ∈ S, ∀ x' ∈ S,
          WithinInf (2 * (m : ℤ)) (fold x) (fold x') :=
        fun x hx x' hx' => h _ (Set.mem_image_of_mem _ hx) _ (Set.mem_image_of_mem _ hx')
      have hsmall := e23_orthant_diameter hconn (by positivity) hfold y hy y' hy'
      exact hfar (by simpa only [← mul_assoc, show (2 : ℤ) * 2 = 4 by norm_num] using hsmall)
  calc
    μ _ ≤ μ _ := measure_mono hsub
    _ ≤ ((A.image fold).card : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ m :=
      e23_sparse_bad_sites μ bad R hind hbad (A.image fold) m
    _ ≤ (A.card : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ m :=
      mul_le_mul_left
        (by exact_mod_cast (Finset.card_image_le (s := A) (f := fold))) _

end PositiveQMetric
