import ThickPoints.StatementCheckCont

/-!
# Checks of `StatementDefs.lean`: cubes, crossings, the annular height

* `cube_eq`, `frontier_cube`: `cube s`, `frontier (cube s)` are the cube `C_s` and its boundary in the libraries; `mem_frontier_cube`: `|x_i| ≤ s` for all `i`, with equality for one `i`.
* `crossings_nonempty`, `bddAbove_height`, `le_annularHeight`, `annularHeight_le_iff`: for `d ≥ 1` and continuous `f` the number `annularHeight f` is the least upper bound of a nonempty bounded set, not a default value.
* `annularHeight_const`: `sup min c = c`. `annularHeight_mono`, `annularHeight_sub_le`: "the path functionals on compact domains are continuous in the field in the supremum norm".
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open HigherDimLFPP.DGZ (cbox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped unitInterval

namespace ThickPoints.ST

variable {d : ℕ}

theorem cube_eq (s : ℝ) : (cube s : Set (Space d)) = cbox 0 s := by
  ext x; exact forall_congr' fun i => by change _ ↔ |x i - 0| ≤ s; rw [sub_zero]

theorem frontier_cube {s : ℝ} (hs : 0 < s) : frontier (cube s : Set (Space d)) = lsph 0 s := by rw [cube_eq, AlmostSureLFPP.ST.mem_boundary_iff hs]

theorem mem_frontier_cube {s : ℝ} (hs : 0 < s) {x : Space d} : x ∈ frontier (cube s) ↔ (∀ i, |x i| ≤ s) ∧ ∃ i, |x i| = s := by
  rw [frontier_cube hs, NonposCharge.mem_lsph_iff]
  have e : ∀ i : Fin d, x i - (0 : Space d) i = x i := fun i => sub_zero _
  simp only [e]

theorem isCompact_cube (s : ℝ) : IsCompact (cube s : Set (Space d)) := by rw [cube_eq]; exact NonposCharge.isCompact_cbox 0 s

/-- `𝒜` is not empty, for `d ≥ 1`: the segment from `0` to `2 e₁`. -/
theorem crossings_nonempty (hd : 0 < d) : (crossings d).Nonempty := by
  let i₀ : Fin d := ⟨0, hd⟩
  let P : Curve d := ⟨fun t => EuclideanSpace.single i₀ (2 * (t : ℝ)), by
    have h : (fun t : I => (EuclideanSpace.single i₀ (2 * (t : ℝ)) : Space d)) = fun t : I => (2 * (t : ℝ)) • (EuclideanSpace.single i₀ 1 : Space d) := by
      funext t; ext i; by_cases hi : i = i₀ <;> simp [hi]
    rw [h]; fun_prop⟩
  have h1 : ∀ (t : I) (i : Fin d), |P t i| ≤ 2 := fun t i => by
    change |(EuclideanSpace.single i₀ (2 * (t : ℝ)) : Space d) i| ≤ 2
    by_cases hi : i = i₀
    · have := t.2.1; have := t.2.2
      simp only [hi, PiLp.single_apply, ite_true]; rw [abs_of_nonneg (by linarith)]; linarith
    · simp [hi]
  refine ⟨P, h1, fun i => ?_, (mem_frontier_cube two_pos).2 ⟨h1 1, i₀, ?_⟩⟩
  · change |(EuclideanSpace.single i₀ (2 * ((0 : I) : ℝ)) : Space d) i| ≤ 1
    simp
  · change |(EuclideanSpace.single i₀ (2 * ((1 : I) : ℝ)) : Space d) i₀| = 2
    simp

theorem bddAbove_height {f : Space d → ℝ} (hf : Continuous f) : BddAbove (height f '' crossings d) := by
  obtain ⟨M, hM⟩ := (isCompact_cube (d := d) 2).bddAbove_image hf.continuousOn
  refine ⟨M, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  exact (height_le hf P 0).trans (hM ⟨P 0, hP.1 0, rfl⟩)

theorem le_annularHeight {f : Space d → ℝ} (hf : Continuous f) {P : Curve d} (hP : P ∈ crossings d) : height f P ≤ annularHeight f :=
  le_csSup (bddAbove_height hf) ⟨P, hP, rfl⟩

/-- `annularHeight f` is the least upper bound of the heights. -/
theorem annularHeight_le_iff (hd : 0 < d) {f : Space d → ℝ} (hf : Continuous f) {a : ℝ} : annularHeight f ≤ a ↔ ∀ P ∈ crossings d, height f P ≤ a := by
  rw [annularHeight, csSup_le_iff (bddAbove_height hf) ((crossings_nonempty hd).image _)]
  exact forall_mem_image

/-- In words: `a < A` if and only if some crossing has `f > a` at all its points. -/
theorem lt_annularHeight_iff (hd : 0 < d) {f : Space d → ℝ} (hf : Continuous f) {a : ℝ} : a < annularHeight f ↔ ∃ P ∈ crossings d, ∀ t, a < f (P t) := by
  rw [← not_le, annularHeight_le_iff hd hf]
  push Not
  refine exists_congr fun P => and_congr_right fun _ => ⟨fun h t => h.trans_le (height_le hf P t), fun h => ?_⟩
  obtain ⟨t, ht⟩ := exists_height_eq hf P
  rw [ht]; exact h t

theorem annularHeight_const (hd : 0 < d) (c : ℝ) : annularHeight (fun _ : Space d => c) = c := by
  have h : ∀ P : Curve d, height (fun _ => c) P = c := fun P => ciInf_const
  refine le_antisymm ((annularHeight_le_iff hd continuous_const).2 fun P _ => (h P).le) ?_
  obtain ⟨P, hP⟩ := crossings_nonempty hd
  exact (h P).symm.le.trans (le_annularHeight continuous_const hP)

/-- **Continuity in the supremum norm** on `Q_2`: if `f ≤ g + c` on `Q_2`, then `A(f) ≤ A(g) + c`. -/
theorem annularHeight_sub_le (hd : 0 < d) {f g : Space d → ℝ} (hf : Continuous f) (hg : Continuous g) {c : ℝ} (h : ∀ x ∈ cube 2, f x ≤ g x + c) : annularHeight f ≤ annularHeight g + c := by
  refine (annularHeight_le_iff hd hf).2 fun P hP => ?_
  obtain ⟨t, ht⟩ := exists_height_eq hg P
  have h1 := le_annularHeight hg hP
  rw [ht] at h1
  exact (height_le hf P t).trans ((h _ (hP.1 t)).trans (by linarith))

end ThickPoints.ST
