import HigherDimLFPP.Perc.Clusters

/-!
The quantitative finite-range counting assertion of Lemma 2.8, with a finite
set of possible starting sites. No field, LFPP, or Q assumption is used.
-/

open MeasureTheory HigherDimLFPP.Perc
open scoped ENNReal

namespace PositiveQMetric

/-- Lemma 2.8: an explicit small marginal threshold gives an exponential
diameter tail for arbitrary star-connected bad sets meeting a finite set. -/
theorem e23_sparse_bad_sites {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (bad : Zd d → Set Ω) (R : ℕ)
    (hind : ProductBound μ bad R)
    (hbad : ∀ x, μ (bad x) ≤
      ((2 * (3 : ℝ≥0∞) ^ d)⁻¹) ^ ((R + 1) ^ d))
    (A : Finset (Zd d)) (m : ℕ) :
    μ {ω | ∃ S : Set (Zd d), ConnIn S SAdj ∧ (∀ y ∈ S, ω ∈ bad y) ∧
      (∃ z ∈ S, z ∈ A) ∧ ∃ y ∈ S, ∃ y' ∈ S, ¬ WithinInf (2 * (m : ℤ)) y y'} ≤
      (A.card : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ m := by
  classical
  let θ : ℝ≥0∞ := (2 * (3 : ℝ≥0∞) ^ d)⁻¹
  have hpow : (1 : ℝ≥0∞) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
  have hθ1 : θ ≤ 1 := by
    apply ENNReal.inv_le_one.mpr
    exact le_trans (by norm_num : (1 : ℝ≥0∞) ≤ 2 * 1)
      (mul_le_mul_right hpow 2)
  have hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹ := by
    dsimp [θ]
    rw [ENNReal.mul_inv (by simp) (by simp), mul_left_comm,
      ENNReal.mul_inv_cancel (by positivity)
      (by finiteness), mul_one]
  have hsub : {ω | ∃ S : Set (Zd d), ConnIn S SAdj ∧ (∀ y ∈ S, ω ∈ bad y) ∧
      (∃ z ∈ S, z ∈ A) ∧ ∃ y ∈ S, ∃ y' ∈ S, ¬ WithinInf (2 * (m : ℤ)) y y'} ⊆
      ⋃ z ∈ A, peierlsEvent bad z m := by
    rintro ω ⟨S, hconn, hS, ⟨z, hzS, hzA⟩, y, hy, y', hy', hfar⟩
    have hw : ∃ w ∈ S, ¬ WithinInf (m : ℤ) w z := by
      by_contra h
      push Not at h
      apply hfar
      simpa only [two_mul] using (h y hy).trans (h y' hy').symm
    obtain ⟨w, hwS, hw⟩ := hw
    simp only [Set.mem_iUnion]
    exact ⟨z, hzA, mem_peierlsEvent_of_reflTransGen hS hzS
      (hconn z hzS w hwS) hw⟩
  calc
    μ _ ≤ μ (⋃ z ∈ A, peierlsEvent bad z m) := measure_mono hsub
    _ ≤ ∑ z ∈ A, μ (peierlsEvent bad z m) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _z ∈ A, (2⁻¹ : ℝ≥0∞) ^ m := Finset.sum_le_sum fun z _ =>
      measure_peierlsEvent_le hbad hind hθ1 le_rfl hθ z m
    _ = (A.card : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ m := by
      rw [Finset.sum_const, nsmul_eq_mul]

end PositiveQMetric
