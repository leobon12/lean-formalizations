import AlmostSureLFPP.NeaSharp
import AlmostSureLFPP.NeaFou
import AlmostSureLFPP.NeaKer
import AlmostSureLFPP.SkelC1

/-!
# J12: perturbed mollifiers

`main_a`: mollifying the sharp cutoff field at a scale much smaller than the cutoff changes it little, on one cell. `main_b`: kernels near the heat kernel whose transforms are below, respectively above, the transform of a given mollifier (from J9).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric

namespace AlmostSureLFPP.Nea

/-- **J12(a)** -/
theorem main_a (d : ℕ) [NeZero d] : Skel.StJ12a d := fun K ϱ η hη => sharp_cell K ϱ η hη

/-- distance `M E4/(k+1)` from the heat kernel, and linear supports, give `NearHeat` -/
theorem nearHeat {κ : ℕ → Mollifier 2} (hs : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, tsupport (κ k).1 ⊆ Metric.closedBall 0 (C * ((k : ℝ) + 1)))
    (hc : ∃ M : ℝ, 0 < M ∧ ∀ (k : ℕ) (x : Space 2), |(κ k).1 x - gam x| ≤ M * rk k * E4 x) : Skel.NearHeat κ := by
  refine ⟨hs, ?_⟩
  obtain ⟨M, hM, h⟩ := hc
  obtain ⟨c, C, hc, hC, H⟩ := cell_tail
  refine ⟨c / M ^ 2, C, by positivity, hC, fun k η hη Ω _ P _ g X hg hX ε y => ?_⟩
  have h1 := H (κ k) (M * rk k) (mul_pos hM (rk_pos k)) (h k) η hη P g X hg hX ε y
  have e : c * η ^ 2 / (M * rk k) ^ 2 = c / M ^ 2 * η ^ 2 * ((k : ℝ) + 1) ^ 2 := by rw [rk]; field_simp
  rwa [e] at h1

/-- **J12(b)**, from J9 in the plane -/
theorem main_b (hJ9 : Skel.StJ9 2) : Skel.StJ12b := fun ϱ => by
  refine ⟨⟨low ϱ, nearHeat (low_supp ϱ) (exists_low ϱ), ct_low ϱ⟩, ?_⟩
  obtain ⟨f, _, hf⟩ := hJ9 (by norm_num) ϱ
  exact ⟨hig ϱ f, nearHeat (hig_supp ϱ f) (exists_hig ϱ f), fun k => exists_level (rk_pos k) (ct_hig ϱ f k) hf⟩

/-- **J12** (both parts) -/
theorem main (d : ℕ) [NeZero d] (hJ9 : Skel.StJ9 2) : Skel.StJ12a d ∧ Skel.StJ12b := ⟨main_a d, main_b hJ9⟩

end AlmostSureLFPP.Nea
