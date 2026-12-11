import PositiveQMetric.S08.OrthantCore

/-!
# SV-08.11: band geometry of folded sites

The fold changes every coordinate's absolute value by at most `16` mesh steps
(`abs_fold_sub_abs_le`), so the domain of a folded site near the band lies in a slightly enlarged
band, and (being inward) in the orthant (`orth_fold_obox_subset`). This is the hypothesis `hfoldU`
of `orthant_good_core` for the clipped band.
-/

noncomputable section
open Set HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)

namespace PositiveQMetric

variable {d : ℕ}

theorem abs_fold_sub_abs_le {clipped : Finset (Fin d)} {s : Fin d → ℤ} (hs : IsSignVec clipped s)
    (y : Zd d) (i : Fin d) :
    |inwardFold clipped s (orthB s) y i| ≤ |y i| + 16 ∧
      |y i| ≤ |inwardFold clipped s (orthB s) y i| + 16 := by
  by_cases hi : i ∈ clipped
  · simp only [inwardFold, hi, if_true, orthB]
    have hs1 : |s i| = 1 := by rcases hs i hi with h | h <;> rw [h] <;> norm_num
    have e : s i * 8 + s i * |y i - s i * 8| = s i * (8 + |y i - s i * 8|) := by ring
    rw [e, abs_mul, hs1, one_mul, abs_of_nonneg (by positivity)]
    have h8 : |s i * 8| = 8 := by rw [abs_mul, hs1]; norm_num
    have t1 := abs_sub (y i) (s i * 8)
    have t2 := abs_sub_abs_le_abs_sub (y i) (s i * 8)
    rw [h8] at t1 t2
    constructor <;> linarith
  · simp only [inwardFold, hi, if_false]; constructor <;> linarith

/-- The domain of a folded site near the band lies in the enlarged band and in the orthant. -/
theorem orth_fold_obox_subset {clipped : Finset (Fin d)} {s : Fin d → ℤ}
    (hs : IsSignVec clipped s) {h : ℝ} (hh : 0 < h) {α β K : ℝ} {y : Zd d} {w : Space d}
    (hw : w ∈ s08Band α β) (hy : latPt h y ∈ obox w (K * h)) :
    obox (latPt h (inwardFold clipped s (orthB s) y)) (2 * h) ⊆
      s08Band (α - (K + 18) * h) (β + (K + 18) * h) ∩ s08Orthant clipped s := by
  intro z hz
  refine ⟨?_, obox_subset_orthant hs hh (inwardFold_mem hs y) hz⟩
  have hc : ∀ i, |z i| ≤ |w i| + (K + 18) * h ∧ |w i| - (K + 18) * h ≤ |z i| := by
    intro i
    have h1 := (hz i).le
    have h2 := (hy i).le
    have hf := abs_fold_sub_abs_le hs y i
    have hf1 : |(inwardFold clipped s (orthB s) y i : ℝ)| ≤ |(y i : ℝ)| + 16 := by
      exact_mod_cast hf.1
    have hf2 : |(y i : ℝ)| ≤ |(inwardFold clipped s (orthB s) y i : ℝ)| + 16 := by
      exact_mod_cast hf.2
    rw [HigherDimLFPP.DGZ.latPt_apply] at h1 h2
    have a1 := abs_sub_abs_le_abs_sub (z i) (h * (inwardFold clipped s (orthB s) y i : ℝ))
    have a2 := abs_sub_abs_le_abs_sub (h * (inwardFold clipped s (orthB s) y i : ℝ)) (z i)
    have a3 := abs_sub_abs_le_abs_sub (h * (y i : ℝ)) (w i)
    have a4 := abs_sub_abs_le_abs_sub (w i) (h * (y i : ℝ))
    rw [abs_sub_comm] at a2 a4
    rw [abs_mul, abs_of_pos hh] at a1 a2 a3 a4
    constructor <;> nlinarith
  obtain ⟨hw1, j, hj⟩ := hw
  exact ⟨fun i => by have := (hc i).1; have := hw1 i; linarith, j, by have := (hc j).2; linarith⟩

end PositiveQMetric

#print axioms PositiveQMetric.orth_fold_obox_subset
