import ThickPoints.GeDefs

/-! # Step G6: estimates for one cutoff `χ` and one function `χ sin θ`, and sums with bounded overlap

`a = 1/ℓ` is the inverse scale. -/

set_option autoImplicit false
noncomputable section
open Set

namespace ThickPoints.Ge

open ThickPoints.Gd (RelGrad)

section Sum

variable {J G : Type*} [Fintype J] [NormedAddCommGroup G]

/-- A sum with at most `N` nonzero terms. -/
theorem norm_sum_le_ncard {S : Set J} {N : ℕ} (hS : S.ncard ≤ N) {B : ℝ} (hB : 0 ≤ B) (v : J → G)
    (h0 : ∀ j ∉ S, v j = 0) (h : ∀ j, ‖v j‖ ≤ B) : ‖∑ j, v j‖ ≤ N * B := by
  classical
  have e : ∑ j, v j = ∑ j ∈ S.toFinite.toFinset, v j :=
    (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => h0 j (by simpa using hj)).symm
  rw [e]
  refine (norm_sum_le_of_le _ fun j _ => h j).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card S]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) hB

theorem norm_sum_le_ncard₂ {S T : Set J} {N : ℕ} (hS : S.ncard ≤ N) (hT : T.ncard ≤ N) {B : ℝ} (hB : 0 ≤ B) (v : J → G)
    (h0 : ∀ j, j ∉ S → j ∉ T → v j = 0) (h : ∀ j, ‖v j‖ ≤ B) : ‖∑ j, v j‖ ≤ 2 * N * B := by
  have := norm_sum_le_ncard (S := S ∪ T) (N := 2 * N) ((Set.ncard_union_le S T).trans (by omega)) hB v
    (fun j hj => h0 j (fun h => hj (Or.inl h)) (fun h => hj (Or.inr h))) h
  simpa using this

end Sum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Outside the ball a cutoff and its derivative vanish. -/
theorem cutoff_zero {χ : E → ℝ} {c x : E} {l : ℝ} (hs : ∀ x, χ x ≠ 0 → ‖x - c‖ ≤ l) (hx : ¬ ‖x - c‖ ≤ l) :
    χ x = 0 ∧ fderiv ℝ χ x = 0 := by
  have h0 : ∀ y, ¬ ‖y - c‖ ≤ l → χ y = 0 := fun y hy => by_contra fun h => hy (hs y h)
  refine ⟨h0 x hx, ?_⟩
  have ho : IsOpen {y : E | l < ‖y - c‖} := isOpen_lt continuous_const (by fun_prop)
  have : χ =ᶠ[nhds x] fun _ => (0 : ℝ) := by
    filter_upwards [ho.mem_nhds (not_le.1 hx)] with y hy using h0 y (not_le.2 hy)
  rw [this.fderiv_eq]; simp

/-- The estimate for the derivative of `χ sin θ`, both points in the ball: `X = χ`, `S = sin θ`, `K = cos θ`, `p = Dθ`, `q = Dχ`. -/
theorem prod_diff_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {X X' S S' K K' a M t : ℝ} {p p' q q' : G}
    (ha : 0 ≤ a) (hM : 0 ≤ M) (ht : 0 ≤ t) (hX' : |X'| ≤ 1) (hS' : |S'| ≤ 1) (hK : |K| ≤ 1) (hK' : |K'| ≤ 1)
    (dX : |X' - X| ≤ M * a * t) (dS : |S' - S| ≤ 2 * a * t) (dK : |K' - K| ≤ 2 * a * t)
    (hp : ‖p‖ ≤ 2 * a) (hq : ‖q‖ ≤ M * a) (dp : ‖p' - p‖ ≤ a ^ 2 * t) (dq : ‖q' - q‖ ≤ M * a ^ 2 * t) :
    ‖(X' • K' • p' + S' • q') - (X • K • p + S • q)‖ ≤ (5 * M + 5) * a ^ 2 * t := by
  have e : (X' • K' • p' + S' • q') - (X • K • p + S • q) =
      X' • K' • (p' - p) + X' • (K' - K) • p + (X' - X) • K • p + S' • (q' - q) + (S' - S) • q := by module
  have e1 : ‖X' • K' • (p' - p)‖ ≤ 1 * (1 * (a ^ 2 * t)) := by
    rw [norm_smul, norm_smul]; gcongr <;> assumption
  have e2 : ‖X' • (K' - K) • p‖ ≤ 1 * ((2 * a * t) * (2 * a)) := by
    rw [norm_smul, norm_smul]; gcongr <;> assumption
  have e3 : ‖(X' - X) • K • p‖ ≤ (M * a * t) * (1 * (2 * a)) := by
    rw [norm_smul, norm_smul]; gcongr <;> assumption
  have e4 : ‖S' • (q' - q)‖ ≤ 1 * (M * a ^ 2 * t) := by
    rw [norm_smul]; gcongr; assumption
  have e5 : ‖(S' - S) • q‖ ≤ (2 * a * t) * (M * a) := by
    rw [norm_smul]; gcongr; assumption
  rw [e]
  refine (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le e1 e2) e3) e4) e5).trans (le_of_eq ?_)
  ring

/-- Near the centre `Df` is `Df(c)` up to an eighth. -/
theorem RelGrad.near {f : E → ℝ} {l R : ℝ} (hl : 0 < l) (hR : 8 ≤ R) (hf : RelGrad f (R * l)) {c x : E}
    (hx : ‖x - c‖ ≤ l) : ‖fderiv ℝ f x - fderiv ℝ f c‖ ≤ ‖fderiv ℝ f c‖ / 8 := by
  have h8 : ‖x - c‖ ≤ R * l := by nlinarith
  refine (hf.lip c x h8).trans ?_
  have : ‖x - c‖ / (R * l) ≤ 1 / 8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  calc _ ≤ ‖fderiv ℝ f c‖ * (1 / 8) := by gcongr
    _ = _ := by ring

section One

variable {f χ : E → ℝ} {c : E} {l R a M : ℝ}

/-- The data of one cutoff at inverse scale `a`. -/
structure One (χ : E → ℝ) (c : E) (a M : ℝ) : Prop where
  diff : Differentiable ℝ χ
  mem : ∀ x, χ x ∈ Icc (0 : ℝ) 1
  supp : ∀ x, χ x ≠ 0 → ‖x - c‖ ≤ a⁻¹
  deriv_le : ∀ x, ‖fderiv ℝ χ x‖ ≤ M * a
  deriv_lip : ∀ x y, ‖fderiv ℝ χ y - fderiv ℝ χ x‖ ≤ M * a ^ 2 * ‖y - x‖

theorem One.abs_le (h : One χ c a M) (x : E) : |χ x| ≤ 1 := by
  rw [abs_of_nonneg (h.mem x).1]; exact (h.mem x).2

theorem One.lip (h : One χ c a M) (x y : E) : |χ y - χ x| ≤ M * a * ‖y - x‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z _ => h.diff z) (fun z _ => h.deriv_le z) (mem_univ x) (mem_univ y)

/-- The phase `θ = f/(ℓ|Df(c)|)`. -/
def phase (f : E → ℝ) (c : E) (a : ℝ) (x : E) : ℝ := a * ‖fderiv ℝ f c‖⁻¹ * f x

theorem hasFDerivAt_phase (hf : Differentiable ℝ f) (x : E) :
    HasFDerivAt (phase f c a) ((a * ‖fderiv ℝ f c‖⁻¹) • fderiv ℝ f x) x := (hf x).hasFDerivAt.const_mul _

variable (ha : 0 < a) (hR : 8 ≤ R) (hf : RelGrad f (R * a⁻¹))
include ha hR hf

theorem phase_deriv_le {x : E} (hx : ‖x - c‖ ≤ a⁻¹) : ‖(a * ‖fderiv ℝ f c‖⁻¹) • fderiv ℝ f x‖ ≤ 2 * a := by
  have hg : 0 < ‖fderiv ℝ f c‖ := norm_pos_iff.2 (hf.ne_zero c)
  have h1 := RelGrad.near (inv_pos.2 ha) hR hf hx
  have h2 : ‖fderiv ℝ f x‖ ≤ 2 * ‖fderiv ℝ f c‖ := by
    linarith [norm_le_norm_add_norm_sub' (fderiv ℝ f x) (fderiv ℝ f c)]
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ a * ‖fderiv ℝ f c‖⁻¹ * (2 * ‖fderiv ℝ f c‖) := by gcongr
    _ = 2 * a := by field_simp

theorem phase_deriv_lip {x y : E} (hx : ‖x - c‖ ≤ a⁻¹) (hy : ‖y - c‖ ≤ a⁻¹) :
    ‖(a * ‖fderiv ℝ f c‖⁻¹) • fderiv ℝ f y - (a * ‖fderiv ℝ f c‖⁻¹) • fderiv ℝ f x‖ ≤ a ^ 2 * ‖y - x‖ := by
  have hg : 0 < ‖fderiv ℝ f c‖ := norm_pos_iff.2 (hf.ne_zero c)
  have hi : 0 < a⁻¹ := inv_pos.2 ha
  have h1 := RelGrad.near hi hR hf hx
  have h2 : ‖fderiv ℝ f x‖ ≤ 2 * ‖fderiv ℝ f c‖ := by
    linarith [norm_le_norm_add_norm_sub' (fderiv ℝ f x) (fderiv ℝ f c)]
  have h3 : ‖y - x‖ ≤ R * a⁻¹ := by
    have : ‖y - x‖ ≤ ‖y - c‖ + ‖x - c‖ := by simpa using norm_sub_le (y - c) (x - c)
    nlinarith
  have h4 : ‖y - x‖ / (R * a⁻¹) ≤ a * ‖y - x‖ / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : a * ‖y - x‖ / 2 * (R * a⁻¹) = ‖y - x‖ * (R / 2) := by field_simp
    rw [this]; nlinarith [norm_nonneg (y - x)]
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ a * ‖fderiv ℝ f c‖⁻¹ * ((2 * ‖fderiv ℝ f c‖) * (a * ‖y - x‖ / 2)) := by
        gcongr; exact (hf.lip x y h3).trans (by gcongr)
    _ = _ := by field_simp

theorem phase_lip {x y : E} (hx : ‖x - c‖ ≤ a⁻¹) (hy : ‖y - c‖ ≤ a⁻¹) :
    |phase f c a y - phase f c a x| ≤ 2 * a * ‖y - x‖ := by
  refine (convex_closedBall c a⁻¹).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
    (fun z _ => (hasFDerivAt_phase hf.diff z).hasFDerivWithinAt) (fun z hz => phase_deriv_le ha hR hf (mem_closedBall_iff_norm.1 hz))
    (mem_closedBall_iff_norm.2 hx) (mem_closedBall_iff_norm.2 hy)

omit ha hR in
/-- The derivative of `χ sin θ`. -/
theorem hasFDerivAt_wave (h : One χ c a M) (x : E) : HasFDerivAt (fun x => χ x * Real.sin (phase f c a x))
    (χ x • Real.cos (phase f c a x) • ((a * ‖fderiv ℝ f c‖⁻¹) • fderiv ℝ f x) + Real.sin (phase f c a x) • fderiv ℝ χ x) x :=
  (h.diff x).hasFDerivAt.mul (hasFDerivAt_phase hf.diff x).sin

theorem wave_deriv_le (hM : 0 ≤ M) (h : One χ c a M) (x : E) :
    ‖fderiv ℝ (fun x => χ x * Real.sin (phase f c a x)) x‖ ≤ (M + 2) * a := by
  rw [(hasFDerivAt_wave hf h x).fderiv]
  by_cases hx : ‖x - c‖ ≤ a⁻¹
  · have e1 : ‖χ x • Real.cos (phase f c a x) • ((a * ‖fderiv ℝ f c‖⁻¹) • fderiv ℝ f x)‖ ≤ 1 * (1 * (2 * a)) := by
      rw [norm_smul, norm_smul _ ((a * ‖fderiv ℝ f c‖⁻¹) • fderiv ℝ f x)]
      gcongr
      · exact h.abs_le x
      · exact Real.abs_cos_le_one _
      · exact phase_deriv_le ha hR hf hx
    have e2 : ‖Real.sin (phase f c a x) • fderiv ℝ χ x‖ ≤ 1 * (M * a) := by
      rw [norm_smul]; gcongr
      · exact Real.abs_sin_le_one _
      · exact h.deriv_le x
    exact (norm_add_le_of_le e1 e2).trans (le_of_eq (by ring))
  · obtain ⟨h0, h1⟩ := cutoff_zero h.supp hx
    rw [h0, h1]; simp; positivity

/-- One point in the ball, the other one outside. -/
theorem wave_deriv_edge (hM : 0 ≤ M) (h : One χ c a M) {x y : E} (hx : ‖x - c‖ ≤ a⁻¹) (hy : ¬ ‖y - c‖ ≤ a⁻¹) :
    ‖χ x • Real.cos (phase f c a x) • ((a * ‖fderiv ℝ f c‖⁻¹) • fderiv ℝ f x) + Real.sin (phase f c a x) • fderiv ℝ χ x‖
      ≤ (5 * M + 5) * a ^ 2 * ‖y - x‖ := by
  obtain ⟨h0, h1⟩ := cutoff_zero h.supp hy
  have dX : |χ x| ≤ M * a * ‖y - x‖ := by simpa [h0] using h.lip x y
  have dq : ‖fderiv ℝ χ x‖ ≤ M * a ^ 2 * ‖y - x‖ := by simpa [h1] using h.deriv_lip x y
  have e1 : ‖χ x • Real.cos (phase f c a x) • ((a * ‖fderiv ℝ f c‖⁻¹) • fderiv ℝ f x)‖ ≤ (M * a * ‖y - x‖) * (1 * (2 * a)) := by
    rw [norm_smul, norm_smul _ ((a * ‖fderiv ℝ f c‖⁻¹) • fderiv ℝ f x)]
    gcongr
    · exact dX
    · exact Real.abs_cos_le_one _
    · exact phase_deriv_le ha hR hf hx
  have e2 : ‖Real.sin (phase f c a x) • fderiv ℝ χ x‖ ≤ 1 * (M * a ^ 2 * ‖y - x‖) := by
    rw [norm_smul]; gcongr; exact Real.abs_sin_le_one _
  refine (norm_add_le_of_le e1 e2).trans ?_
  have : 0 ≤ a ^ 2 * ‖y - x‖ := by positivity
  nlinarith [mul_nonneg hM this]

/-- **The derivative of `χ sin θ` is Lipschitz.** -/
theorem wave_deriv_lip (hM : 0 ≤ M) (h : One χ c a M) (x y : E) :
    ‖fderiv ℝ (fun x => χ x * Real.sin (phase f c a x)) y - fderiv ℝ (fun x => χ x * Real.sin (phase f c a x)) x‖
      ≤ (5 * M + 5) * a ^ 2 * ‖y - x‖ := by
  rw [(hasFDerivAt_wave hf h x).fderiv, (hasFDerivAt_wave hf h y).fderiv]
  by_cases hx : ‖x - c‖ ≤ a⁻¹ <;> by_cases hy : ‖y - c‖ ≤ a⁻¹
  · have hθ := phase_lip ha hR hf hx hy
    refine prod_diff_le ha.le hM (norm_nonneg _) (h.abs_le y) (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
      (Real.abs_cos_le_one _) (h.lip x y) ?_ ?_ (phase_deriv_le ha hR hf hx) (h.deriv_le x) (phase_deriv_lip ha hR hf hx hy)
      (h.deriv_lip x y)
    · exact (Real.abs_sin_sub_sin_le _ _).trans hθ
    · exact (Real.abs_cos_sub_cos_le _ _).trans hθ
  · have e := wave_deriv_edge ha hR hf hM h hx hy
    obtain ⟨h0, h1⟩ := cutoff_zero h.supp hy
    rw [h0, h1, zero_smul, smul_zero, add_zero, zero_sub, norm_neg]
    exact e
  · have e := wave_deriv_edge ha hR hf hM h hy hx
    obtain ⟨h0, h1⟩ := cutoff_zero h.supp hx
    rw [h0, h1, zero_smul, smul_zero, add_zero, sub_zero, norm_sub_rev y x]
    exact e
  · obtain ⟨h0, h1⟩ := cutoff_zero h.supp hx
    obtain ⟨h2, h3⟩ := cutoff_zero h.supp hy
    rw [h0, h1, h2, h3]; simp; positivity

end One

end ThickPoints.Ge
