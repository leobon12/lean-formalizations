import PositiveQMetric.Prelim.E23SparseSites
import PositiveQMetric.Prelim.E23ExponentialNumerics

/-! The exponential form of Lemma 2.8, including diameter threshold zero. -/

open MeasureTheory HigherDimLFPP.Perc
open scoped ENNReal

namespace PositiveQMetric

/-- Lemma 2.8 in the paper's exponential form. Integer diameter at least m
means that some coordinate difference exceeds m-1. The constants are
explicit: C = 2 and c = log(2)/4 > 0. -/
theorem e23_sparse_bad_sites_exponential {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (bad : Zd d → Set Ω) (R : ℕ)
    (hind : ProductBound μ bad R)
    (hbad : ∀ x, μ (bad x) ≤
      ((2 * (3 : ℝ≥0∞) ^ d)⁻¹) ^ ((R + 1) ^ d))
    (A : Finset (Zd d)) (m : ℕ) :
    μ {ω | ∃ S : Set (Zd d), ConnIn S SAdj ∧ (∀ y ∈ S, ω ∈ bad y) ∧
      (∃ z ∈ S, z ∈ A) ∧
      ∃ y ∈ S, ∃ y' ∈ S, ¬ WithinInf ((m : ℤ) - 1) y y'} ≤
      ENNReal.ofReal (2 * (A.card : ℝ) *
        Real.exp (-(Real.log 2 / 4) * (m : ℝ))) := by
  classical
  by_cases hA : A.Nonempty
  · by_cases hm : m = 0
    · subst m
      have hμ : μ Set.univ ≤ 1 := by simpa using hind ∅ (by simp)
      have hcard : (1 : ℝ≥0∞) ≤ A.card := by
        exact_mod_cast Finset.one_le_card.mpr hA
      calc
        μ _ ≤ 1 := (measure_mono (Set.subset_univ _)).trans hμ
        _ ≤ (A.card : ℝ≥0∞) := hcard
        _ ≤ _ := by
          simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]
          simpa only [ENNReal.ofReal_ofNat, one_mul] using
            mul_le_mul_left (by norm_num : (1 : ℝ≥0∞) ≤ 2) (A.card : ℝ≥0∞)
    · let k := (m - 1) / 2
      have hk : 2 * (k : ℤ) ≤ (m : ℤ) - 1 := by dsimp [k]; omega
      have hsub : {ω | ∃ S : Set (Zd d), ConnIn S SAdj ∧ (∀ y ∈ S, ω ∈ bad y) ∧
          (∃ z ∈ S, z ∈ A) ∧
          ∃ y ∈ S, ∃ y' ∈ S, ¬ WithinInf ((m : ℤ) - 1) y y'} ⊆
          {ω | ∃ S : Set (Zd d), ConnIn S SAdj ∧ (∀ y ∈ S, ω ∈ bad y) ∧
          (∃ z ∈ S, z ∈ A) ∧
          ∃ y ∈ S, ∃ y' ∈ S, ¬ WithinInf (2 * (k : ℤ)) y y'} := by
        rintro ω ⟨S, hS, hbadS, hz, y, hy, y', hy', hfar⟩
        exact ⟨S, hS, hbadS, hz, y, hy, y', hy', fun h => hfar (h.mono hk)⟩
      calc
        μ _ ≤ μ _ := measure_mono hsub
        _ ≤ (A.card : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ k :=
          e23_sparse_bad_sites μ bad R hind hbad A k
        _ ≤ (A.card : ℝ≥0∞) *
            ENNReal.ofReal (2 * Real.exp (-(Real.log 2 / 4) * (m : ℝ))) :=
          mul_le_mul_right (e23_geometric_le_exponential k m (by dsimp [k]; omega)) _
        _ = _ := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg A.card)]
          congr 1
          ring
  · have hAe : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    simp [hAe]

end PositiveQMetric
