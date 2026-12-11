import PositiveQMetric.S21.UnitLowerAll

/-!
# SV-21.9: spatial coloring of the grid labels

Grid sites `gridPoint u k` (mesh `u`) colored by the residues `k mod M` (`M^d` colors):
two distinct sites of the same color are at cubical distance `≥ M u`, so cubical
regions of radius `ρ < M u / 2` about same-colored sites are pairwise disjoint.
-/

set_option autoImplicit false
noncomputable section
open Set

namespace PositiveQMetric

/-- The color of a grid index: its residues modulo `M`. -/
def s21GridColor {d : ℕ} (M : ℕ) (k : Fin d → ℤ) : Fin d → ℤ := fun i => k i % M

/-- **Same-colored distinct grid sites are `M u` apart.** -/
theorem s21_gridColor_sep {d : ℕ} {u : ℝ} (hu : 0 < u) {M : ℕ}
    {k k' : Fin d → ℤ} (hcol : s21GridColor M k = s21GridColor M k') (hne : k ≠ k') :
    (M : ℝ) * u ≤ cubicalRadius (gridPoint u k - gridPoint u k') := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ k' i := by
    by_contra h; push_neg at h; exact hne (funext h)
  have hmod : k i % (M : ℤ) = k' i % (M : ℤ) := congrFun hcol i
  have hdvd : (M : ℤ) ∣ k i - k' i := Int.ModEq.dvd hmod.symm |> fun h => by
    simpa using h
  have hne' : k i - k' i ≠ 0 := sub_ne_zero.mpr hi
  have habs : (M : ℤ) ≤ |k i - k' i| := Int.le_of_dvd (abs_pos.mpr hne') ((dvd_abs _ _).mpr hdvd)
  have habsR : (M : ℝ) ≤ |((k i : ℝ) - (k' i : ℝ))| := by exact_mod_cast habs
  have hcomp := norm_le_pi_norm (fun j : Fin d => (gridPoint u k - gridPoint u k') j) i
  have hval : (gridPoint u k - gridPoint u k') i = ((k i : ℝ) - (k' i : ℝ)) * u := by
    simp only [gridPoint, PiLp.sub_apply]
    ring
  calc (M : ℝ) * u ≤ |((k i : ℝ) - (k' i : ℝ))| * u := mul_le_mul_of_nonneg_right habsR hu.le
    _ = ‖(gridPoint u k - gridPoint u k') i‖ := by
        rw [hval, Real.norm_eq_abs, abs_mul, abs_of_pos hu]
    _ ≤ cubicalRadius (gridPoint u k - gridPoint u k') := hcomp

/-- **Disjoint working regions within a color.** -/
theorem s21_gridColor_disjoint {d : ℕ} {u ρ : ℝ} (hu : 0 < u) {M : ℕ}
    (hρ : 2 * ρ < M * u) {k k' : Fin d → ℤ} (hcol : s21GridColor M k = s21GridColor M k')
    (hne : k ≠ k') :
    Disjoint {x : Space d | cubicalRadius (x - gridPoint u k) ≤ ρ}
      {x : Space d | cubicalRadius (x - gridPoint u k') ≤ ρ} := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have hsep := s21_gridColor_sep hu hcol hne
  have htri : cubicalRadius (gridPoint u k - gridPoint u k') ≤
      cubicalRadius (x - gridPoint u k) + cubicalRadius (x - gridPoint u k') := by
    have : gridPoint u k - gridPoint u k' = (x - gridPoint u k') - (x - gridPoint u k) := by abel
    rw [this]
    unfold cubicalRadius
    have h1 := norm_sub_le (fun i : Fin d => (x - gridPoint u k') i) (fun i : Fin d => (x - gridPoint u k) i)
    have h2 : (fun i : Fin d => ((x - gridPoint u k') - (x - gridPoint u k)) i) =
        (fun i : Fin d => (x - gridPoint u k') i) - (fun i : Fin d => (x - gridPoint u k) i) := by
      funext i; simp
    rw [h2]; linarith
  have h1 : cubicalRadius (x - gridPoint u k) ≤ ρ := hx
  have h2 : cubicalRadius (x - gridPoint u k') ≤ ρ := hx'
  linarith

/-- The number of colors is `M^d`. -/
theorem s21_gridColor_card {d : ℕ} (M : ℕ) (hM : 0 < M) (S : Finset (Fin d → ℤ)) :
    ((S.image (s21GridColor M)).card : ℝ) ≤ (M : ℝ) ^ d := by
  have hsub : S.image (s21GridColor M) ⊆ Fintype.piFinset fun _ : Fin d => Finset.Ico (0 : ℤ) M := by
    intro c hc
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hc
    rw [Fintype.mem_piFinset]
    intro i
    simp only [s21GridColor, Finset.mem_Ico]
    exact ⟨Int.emod_nonneg _ (by exact_mod_cast hM.ne'), Int.emod_lt_of_pos _ (by exact_mod_cast hM)⟩
  have := Finset.card_le_card hsub
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Ico,
    sub_zero, Int.toNat_natCast] at this
  exact_mod_cast this

end PositiveQMetric

#print axioms PositiveQMetric.s21_gridColor_sep
#print axioms PositiveQMetric.s21_gridColor_disjoint
#print axioms PositiveQMetric.s21_gridColor_card
