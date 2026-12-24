import ChargeContinuity.SkelQ

/-!
# `StQ2a`: finitely many frames serve all pairs of contacts

Every pair `x`, `y` on the unit sphere with `x ≠ y` has an exact frame: `e₁ = (y-x)/|y-x|`, `a = |x-y|/2`, and `e₂` in the direction of `(x+y)/2`, `c = |x+y|/2` (any unit vector orthogonal to `e₁` if `x + y = 0`; here `2 ≤ d` is used).
The set of orthonormal pairs is compact, so it has a finite net of mesh `a₁/1000` inside itself; since `a, c ≤ 1` the error is at most `2 a₁/1000`.
-/

set_option autoImplicit false
noncomputable section
open Set Metric
open PositiveQMetric
open scoped RealInnerProductSpace

namespace ChargeContinuity.Q2a

variable {d : ℕ}

/-- the orthonormal pairs -/
def frames (d : ℕ) : Set (Space d × Space d) := {e | ‖e.1‖ = 1 ∧ ‖e.2‖ = 1 ∧ ⟪e.1, e.2⟫ = 0}

theorem isCompact_frames : IsCompact (frames d) := by
  refine ((isCompact_sphere (0 : Space d) 1).prod (isCompact_sphere (0 : Space d) 1)).of_isClosed_subset ?_ ?_
  · exact (isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const))
  · rintro e ⟨h1, h2, -⟩
    exact ⟨by simpa using h1, by simpa using h2⟩

/-- a unit vector orthogonal to a given vector, for `2 ≤ d` -/
theorem exists_orth (hd : 2 ≤ d) (e : Space d) : ∃ u : Space d, ‖u‖ = 1 ∧ ⟪e, u⟫ = 0 := by
  have hne : (Submodule.span ℝ {e})ᗮ ≠ ⊥ := by
    intro h
    rw [Submodule.orthogonal_eq_bot_iff] at h
    have h1 := finrank_span_le_card (R := ℝ) ({e} : Set (Space d))
    rw [h, finrank_top, finrank_euclideanSpace, Fintype.card_fin, Set.toFinset_singleton, Finset.card_singleton] at h1
    omega
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu0
  refine ⟨‖u‖⁻¹ • u, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  · rw [inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hu, mul_zero]

/-- a vector orthogonal to `e` is a nonnegative multiple of a unit vector orthogonal to `e` -/
theorem exists_dir (hd : 2 ≤ d) (e m : Space d) (h : ⟪e, m⟫ = 0) : ∃ u : Space d, ‖u‖ = 1 ∧ ⟪e, u⟫ = 0 ∧ ‖m‖ • u = m := by
  by_cases hm : m = 0
  · obtain ⟨u, h1, h2⟩ := exists_orth hd e
    exact ⟨u, h1, h2, by simp [hm]⟩
  · have hn : ‖m‖ ≠ 0 := norm_ne_zero_iff.2 hm
    refine ⟨‖m‖⁻¹ • m, ?_, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    · rw [inner_smul_right, h, mul_zero]
    · rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

/-- **The exact frame of a pair of contacts** -/
theorem exists_frame (hd : 2 ≤ d) {x y : Space d} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : x ≠ y) :
    ∃ e ∈ frames d, ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ x = -(‖x - y‖ / 2) • e.1 + c • e.2 ∧ y = (‖x - y‖ / 2) • e.1 + c • e.2 := by
  have hn : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hxy)
  have ho : ⟪‖x - y‖⁻¹ • (y - x), (1 / 2 : ℝ) • (x + y)⟫ = 0 := by
    rw [inner_smul_left, inner_smul_right, add_comm x y, real_inner_comm, real_inner_add_sub_eq_zero_iff y x |>.2 (hy.trans hx.symm)]
    simp
  obtain ⟨u, h1, h2, h3⟩ := exists_dir hd _ _ ho
  have h4 : (‖x - y‖ / 2) • (‖x - y‖⁻¹ • (y - x)) = (1 / 2 : ℝ) • (y - x) := by
    rw [smul_smul]; congr 1; field_simp
  refine ⟨(‖x - y‖⁻¹ • (y - x), u), ⟨?_, h1, h2⟩, ‖(1 / 2 : ℝ) • (x + y)‖, norm_nonneg _, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, norm_sub_rev y x, inv_mul_cancel₀ hn]
  · rw [norm_smul]
    have := norm_add_le x y
    rw [hx, hy] at this
    norm_num
    linarith
  · dsimp only
    rw [h3, neg_smul, h4]; module
  · dsimp only
    rw [h3, h4]; module

/-- moving the frame by `δ` moves the point by at most `2δ` -/
theorem err {e e' : Space d × Space d} {a c δ : ℝ} (ha : |a| ≤ 1) (hc : |c| ≤ 1) (h : dist e e' < δ) :
    ‖(a • e.1 + c • e.2) - (a • e'.1 + c • e'.2)‖ ≤ 2 * δ := by
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at h
  have h1 : (a • e.1 + c • e.2) - (a • e'.1 + c • e'.2) = a • (e.1 - e'.1) + c • (e.2 - e'.2) := by module
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h2 := mul_le_mul ha h.1.le (norm_nonneg _) zero_le_one
  have h3 := mul_le_mul hc h.2.le (norm_nonneg _) zero_le_one
  linarith

/-- **`StQ2a`.** Finitely many frames serve all pairs of contacts. -/
theorem main (hd : 2 ≤ d) : Skel.StQ2a d := by
  intro a₁ ha₁
  obtain ⟨T, hT, hfin, hcov⟩ := (isCompact_frames (d := d)).finite_cover_balls (e := a₁ / 1000) (by positivity)
  refine ⟨hfin.toFinset, fun e he => hT (hfin.mem_toFinset.1 he), fun x y hx hy hxy => ?_⟩
  have hne : x ≠ y := by
    rintro rfl
    rw [sub_self, norm_zero] at hxy
    linarith
  obtain ⟨e, he, c, hc0, hc1, hxe, hye⟩ := exists_frame hd hx hy hne
  obtain ⟨e', he', hd'⟩ := mem_iUnion₂.1 (hcov he)
  have ha : |‖x - y‖ / 2| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    have := norm_sub_le x y
    rw [hx, hy] at this
    linarith
  have hc : |c| ≤ 1 := by rwa [abs_of_nonneg hc0]
  refine ⟨e', hfin.mem_toFinset.2 he', ‖x - y‖ / 2, c, by linarith, hc0, ?_, ?_⟩
  · have := err (a := -(‖x - y‖ / 2)) (by rwa [abs_neg]) hc (mem_ball.1 hd')
    rw [← hxe] at this
    linarith
  · have := err ha hc (mem_ball.1 hd')
    rw [← hye] at this
    linarith

end ChargeContinuity.Q2a
