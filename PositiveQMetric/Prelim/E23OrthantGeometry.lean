import HigherDimLQGMetric.DGZ.Fold

/-! Diameter control for the coordinatewise folding onto a fixed orthant. -/

open HigherDimLFPP.Perc HigherDimLQGMetric.DGZ

namespace PositiveQMetric

/-- Folding a star-connected set onto the nonnegative orthant loses at most a
factor two in diameter. Connectivity is essential when a coordinate changes sign. -/
theorem e23_orthant_diameter {d : ℕ} {S : Set (Zd d)} (hS : ConnIn S SAdj)
    {D : ℤ} (hD : 0 ≤ D)
    (hfold : ∀ x ∈ S, ∀ y ∈ S,
      WithinInf D (fun i => |x i|) (fun i => |y i|)) :
    ∀ x ∈ S, ∀ y ∈ S, WithinInf (2 * D) x y := by
  intro x hx y hy i
  have hxy := hfold x hx y hy i
  have hzero (hlo : min (x i) (y i) ≤ 0) (hhi : 0 ≤ max (x i) (y i)) :
      |x i - y i| ≤ 2 * D := by
    obtain ⟨z, hz, hz0⟩ := exists_mem_apply_eq_of_reflTransGen
      (fun _ _ h => h.withinInf) hx (hS x hx y hy) i 0 hlo hhi
    have hxD : |x i| ≤ D := by simpa [hz0] using hfold x hx z hz i
    have hyD : |y i| ≤ D := by simpa [hz0] using hfold y hy z hz i
    calc
      |x i - y i| ≤ |x i| + |y i| := abs_sub _ _
      _ ≤ D + D := add_le_add hxD hyD
      _ = 2 * D := by ring
  rcases le_total 0 (x i) with hx0 | hx0 <;>
    rcases le_total 0 (y i) with hy0 | hy0
  · simp only [abs_of_nonneg hx0, abs_of_nonneg hy0] at hxy
    exact hxy.trans (by omega)
  · exact hzero (by omega) (by omega)
  · exact hzero (by omega) (by omega)
  · simp only [abs_of_nonpos hx0, abs_of_nonpos hy0, neg_sub_neg, abs_sub_comm] at hxy
    exact hxy.trans (by omega)

end PositiveQMetric
