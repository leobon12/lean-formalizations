import ChargeContinuity.Q3Defs

/-!
# The position of one lead

Everything is proved for the left lead; the right lead is the left lead in the frame `-e₁` (`Config.symm`).
Three affine functions are enough: the first coordinate `X z = ⟪e₁, z⟫`, the second coordinate `Y z = ⟪e₂, z⟫` and `X z - Y z / 2`. The last one is `≤ -0.28` on `[g, corner]` and `≥ -0.182` on the trial ball and on the horizontal segments of both leads.
-/

set_option autoImplicit false
open Set Metric
open scoped RealInnerProductSpace

namespace ChargeContinuity.Q3

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {e₁ e₂ : V} {a₁ ρ s₀ : ℝ} {x y gm gp o pm pp : V} {r' h₀ aS : ℝ}

theorem Config.symm (H : Config e₁ e₂ a₁ ρ s₀ x y gm gp o pm pp r' h₀ aS) : Config (-e₁) e₂ a₁ ρ s₀ y x gp gm o pp pm r' h₀ aS where
  norm_e₁ := by rw [norm_neg, H.norm_e₁]
  norm_e₂ := H.norm_e₂
  orth := by rw [inner_neg_left, H.orth, neg_zero]
  ρ_pos := H.ρ_pos
  ρ_le := H.ρ_le
  ρ_le_a₁ := H.ρ_le_a₁
  norm_x := H.norm_y
  norm_y := H.norm_x
  frame := by
    obtain ⟨a, c, h1, h2, h3, h4⟩ := H.frame
    exact ⟨a, c, h1, h2, by simpa using h4, by simpa using h3⟩
  le_s₀ := H.le_s₀
  s₀_le := H.s₀_le
  norm_gm := H.norm_gp
  norm_gp := H.norm_gm
  near_gm := H.near_gp
  near_gp := H.near_gm
  trial := H.trial
  pm_mem := H.pp_mem
  pp_mem := H.pm_mem
  h₀_pos := H.h₀_pos
  h₀_lt := by rw [inner_neg_left, inner_neg_left]; linarith [H.h₀_lt]
  aS_pos := H.aS_pos

theorem slab_neg (e₁ o pm pp : V) (r' h₀ : ℝ) : slab (-e₁) o pp pm r' h₀ = slab e₁ o pm pp r' h₀ := by
  ext z
  simp only [slab, mem_ofPred_eq, inner_neg_left]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩

/-- A coordinate moves by at most the distance. -/
theorem coord_sub {e : V} (he : ‖e‖ = 1) (z w : V) : |⟪e, z⟫ - ⟪e, w⟫| ≤ dist z w := by
  rw [← inner_sub_right, dist_eq_norm]
  simpa [he] using abs_real_inner_le_norm e (z - w)

theorem coord_le {e : V} (he : ‖e‖ = 1) (z : V) : |⟪e, z⟫| ≤ ‖z‖ := by simpa [he] using abs_real_inner_le_norm e z

theorem convex_coord (e₁ e₂ : V) (α β c : ℝ) : Convex ℝ {z : V | α * ⟪e₁, z⟫ + β * ⟪e₂, z⟫ ≤ c} := by
  intro z hz w hw s t hs ht hst
  simp only [mem_ofPred_eq, inner_add_right, real_inner_smul_right] at *
  have : c = s * c + t * c := by rw [← add_mul, hst, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hz hs, mul_le_mul_of_nonneg_left hw ht]

namespace Config
variable (H : Config e₁ e₂ a₁ ρ s₀ x y gm gp o pm pp r' h₀ aS)
include H

theorem a₁_le : a₁ ≤ 201 / 100 := by
  obtain ⟨a, c, h1, h2, h3, -⟩ := H.frame
  have h4 := (abs_le.1 (coord_sub H.norm_e₁ x (-a • e₁ + c • e₂)))
  rw [dist_eq_norm] at h4
  have h5 := abs_le.1 (coord_le H.norm_e₁ x)
  have h6 : ⟪e₁, -a • e₁ + c • e₂⟫ = -a := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, H.orth, real_inner_self_eq_norm_sq, H.norm_e₁]; ring
  rw [h6] at h4
  rw [H.norm_x] at h5
  linarith [h4.1, h4.2, h5.1]

/-- The entrance point: first coordinate `≤ -10ρ`, and `X - Y/2 ≤ -0.28`. -/
theorem gm_coord : ⟪e₁, gm⟫ ≤ -(10 * ρ) ∧ ⟪e₁, gm⟫ - ⟪e₂, gm⟫ / 2 ≤ -(28 / 100) := by
  obtain ⟨a, c, h1, h2, h3, -⟩ := H.frame
  have ha₁ := H.a₁_le
  have hρ := H.ρ_pos
  have hρ' := H.ρ_le
  have hρa := H.ρ_le_a₁
  have hs := H.le_s₀
  have hs' := H.s₀_le
  have hX : ⟪e₁, -a • e₁ + c • e₂⟫ = -a := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, H.orth, real_inner_self_eq_norm_sq, H.norm_e₁]; ring
  have hY : ⟪e₂, -a • e₁ + c • e₂⟫ = c := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm, H.orth, real_inner_self_eq_norm_sq, H.norm_e₂]; ring
  have hac : 1 - a₁ / 500 ≤ a + c := by
    have h4 : ‖x‖ ≤ ‖x - (-a • e₁ + c • e₂)‖ + ‖-a • e₁ + c • e₂‖ := by simpa using norm_add_le (x - (-a • e₁ + c • e₂)) (-a • e₁ + c • e₂)
    have h5 : ‖-a • e₁ + c • e₂‖ ≤ a + c := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, H.norm_e₁, H.norm_e₂, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_nonneg h2, abs_of_nonneg (by linarith : 0 ≤ a)]; linarith
    rw [H.norm_x] at h4; linarith
  have hx1 := abs_le.1 (coord_sub H.norm_e₁ x (-a • e₁ + c • e₂))
  have hx2 := abs_le.1 (coord_sub H.norm_e₂ x (-a • e₁ + c • e₂))
  have hg1 := abs_le.1 (coord_sub H.norm_e₁ gm (s₀ • x))
  have hg2 := abs_le.1 (coord_sub H.norm_e₂ gm (s₀ • x))
  rw [dist_eq_norm] at hx1 hx2 hg1 hg2
  rw [hX] at hx1
  rw [hY] at hx2
  rw [real_inner_smul_right] at hg1 hg2
  have hn := H.near_gm
  have hs0 : 9 / 10 ≤ s₀ := by linarith
  have h6 : ⟪e₁, x⟫ ≤ -(a₁ / 2 - a₁ / 500) := by linarith [hx1.2]
  have h7 : ⟪e₁, x⟫ - ⟪e₂, x⟫ / 2 ≤ -(49 / 100) := by linarith [hx1.2, hx2.1]
  have h8 : s₀ * ⟪e₁, x⟫ ≤ 9 / 10 * -(a₁ / 2 - a₁ / 500) := by nlinarith
  have h9 : s₀ * (⟪e₁, x⟫ - ⟪e₂, x⟫ / 2) ≤ 9 / 10 * -(49 / 100) := by nlinarith
  constructor
  · linarith [hg1.2]
  · linarith [hg1.2, hg2.1]

/-- Points of the closed trial ball. -/
theorem ball_coord {z : V} (hz : z ∈ closedBall o r') : -(1 / 100) ≤ ⟪e₁, z⟫ ∧ ⟪e₁, z⟫ ≤ 1 / 100 ∧ 1 / 3 - 1 / 100 ≤ ⟪e₂, z⟫ ∧ ⟪e₂, z⟫ ≤ 1 / 3 + 1 / 100 ∧ ‖z‖ ≤ 1 / 3 + 1 / 100 := by
  have h : dist z ((1 / 3 : ℝ) • e₂) ≤ 1 / 100 := by
    have h1 := dist_triangle z o ((1 / 3 : ℝ) • e₂)
    rw [dist_eq_norm o] at h1
    linarith [mem_closedBall.1 hz, H.trial]
  have h1 := abs_le.1 ((coord_sub H.norm_e₁ z ((1 / 3 : ℝ) • e₂)).trans h)
  have h2 := abs_le.1 ((coord_sub H.norm_e₂ z ((1 / 3 : ℝ) • e₂)).trans h)
  rw [real_inner_smul_right, H.orth] at h1
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, H.norm_e₂] at h2
  refine ⟨by linarith [h1.1], by linarith [h1.2], by linarith [h2.1], by linarith [h2.2], ?_⟩
  have h3 : ‖z‖ ≤ ‖z - (1 / 3 : ℝ) • e₂‖ + ‖(1 / 3 : ℝ) • e₂‖ := by simpa using norm_add_le (z - (1 / 3 : ℝ) • e₂) ((1 / 3 : ℝ) • e₂)
  rw [← dist_eq_norm, norm_smul, H.norm_e₂] at h3
  norm_num at h3 ⊢; linarith

theorem corner_coord : ⟪e₁, corner e₁ pm⟫ = -(3 / 25) ∧ ⟪e₂, corner e₁ pm⟫ = ⟪e₂, pm⟫ ∧ ‖corner e₁ pm‖ ≤ 48 / 100 := by
  have hp := H.ball_coord H.pm_mem
  refine ⟨?_, ?_, ?_⟩
  · rw [corner, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, H.norm_e₁]; ring
  · rw [corner, inner_add_right, real_inner_smul_right, real_inner_comm e₁ e₂, H.orth]; ring
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, H.norm_e₁, Real.norm_eq_abs, mul_one]
    have : |-(3 / 25) - ⟪e₁, pm⟫| ≤ 13 / 100 := abs_le.2 ⟨by linarith [hp.2.1], by linarith [hp.1]⟩
    linarith [hp.2.2.2.2]

/-- The first segment of the lead. -/
theorem seg₁_coord {u : V} (hu : u ∈ segment ℝ gm (corner e₁ pm)) : ⟪e₁, u⟫ ≤ -(10 * ρ) ∧ ⟪e₁, u⟫ - ⟪e₂, u⟫ / 2 ≤ -(28 / 100) := by
  have hp := H.ball_coord H.pm_mem
  have hc := H.corner_coord
  have hg := H.gm_coord
  have hρ := H.ρ_le
  constructor
  · have := (convex_coord e₁ e₂ 1 0 (-(10 * ρ))).segment_subset (x := gm) (y := corner e₁ pm) (by simpa using hg.1) (by simp [hc.1]; linarith) hu
    simpa using this
  · have := (convex_coord e₁ e₂ 1 (-(1 / 2)) (-(28 / 100))).segment_subset (x := gm) (y := corner e₁ pm)
      (by simp only [mem_ofPred_eq]; linarith [hg.2]) (by simp only [mem_ofPred_eq]; rw [hc.1, hc.2.1]; linarith) hu
    simp only [mem_ofPred_eq] at this; linarith

/-- The horizontal segment of the lead. -/
theorem seg₂_coord {u : V} (hu : u ∈ segment ℝ (corner e₁ pm) pm) : ⟪e₁, u⟫ ≤ ⟪e₁, pm⟫ ∧ -(3 / 25) ≤ ⟪e₁, u⟫ ∧ ⟪e₂, u⟫ = ⟪e₂, pm⟫ := by
  have hp := H.ball_coord H.pm_mem
  have hc := H.corner_coord
  refine ⟨?_, ?_, ?_⟩
  · have := (convex_coord e₁ e₂ 1 0 ⟪e₁, pm⟫).segment_subset (x := corner e₁ pm) (y := pm) (by simp [hc.1]; linarith) (by simp) hu
    simpa using this
  · have := (convex_coord e₁ e₂ (-1) 0 (3 / 25)).segment_subset (x := corner e₁ pm) (y := pm) (by simp [hc.1]) (by simp only [mem_ofPred_eq]; linarith) hu
    simp only [mem_ofPred_eq] at this; linarith
  · obtain ⟨s, t, -, -, hst, rfl⟩ := hu
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hc.2.1, ← add_mul, hst, one_mul]

/-- `|z| - s₀ ≤ -(3/10)|z - g|` on the whole lead. -/
theorem lead_depth {z : V} (hz : z ∈ lead e₁ gm pm) : ‖z‖ - s₀ ≤ -(3 / 10) * dist z gm := by
  have hs : 9 / 10 ≤ s₀ := by linarith [H.le_s₀, H.ρ_le]
  have hconv : Convex ℝ {z : V | ‖z‖ + (3 / 10) * dist z gm ≤ s₀} := by
    have h1 : ConvexOn ℝ univ fun z : V => ‖z‖ + (3 / 10) * dist z gm :=
      (convexOn_norm convex_univ).add ((convexOn_dist gm convex_univ).smul (by norm_num : (0 : ℝ) ≤ 3 / 10))
    simpa using h1.convex_le s₀
  have hsmall : ∀ u : V, ‖u‖ ≤ 48 / 100 → u ∈ {z : V | ‖z‖ + (3 / 10) * dist z gm ≤ s₀} := fun u hu => by
    have := dist_le_norm_add_norm u gm
    rw [H.norm_gm] at this
    simp only [mem_ofPred_eq]; linarith
  have hg : gm ∈ {z : V | ‖z‖ + (3 / 10) * dist z gm ≤ s₀} := by simp [H.norm_gm]
  have hc := hsmall _ H.corner_coord.2.2
  have hp := hsmall pm (by linarith [(H.ball_coord H.pm_mem).2.2.2.2])
  have : z ∈ {z : V | ‖z‖ + (3 / 10) * dist z gm ≤ s₀} := hz.elim (fun h => hconv.segment_subset hg hc h) (fun h => hconv.segment_subset hc hp h)
  simp only [mem_ofPred_eq] at this; linarith

/-- The lead has distance `≥ h₀` from the slab in the trial ball. -/
theorem lead_slab {z z' : V} (hz : z ∈ lead e₁ gm pm) (hz' : z' ∈ slab e₁ o pm pp r' h₀) : h₀ ≤ dist z z' := by
  have h1 := abs_le.1 (coord_sub H.norm_e₁ z z')
  have h2 := abs_le.1 (coord_sub H.norm_e₂ z z')
  have hb := H.ball_coord hz'.1
  rcases hz with hz | hz
  · have := H.seg₁_coord hz
    linarith [h1.1, h2.2, H.h₀_lt, (H.ball_coord H.pp_mem).2.1, (H.ball_coord H.pm_mem).1]
  · have := H.seg₂_coord hz
    linarith [h1.1, hz'.2.1]

/-- On the segment from the contact `x` to `g₋`: `|z| - s₀ ≥ (3/4)|z - g₋|`. -/
theorem outer_depth {z : V} (hz : z ∈ segment ℝ x gm) : 3 / 4 * dist z gm ≤ ‖z‖ - s₀ := by
  have hρ := H.ρ_pos
  have hρ' := H.ρ_le
  have hs1 := H.le_s₀
  have hs2 := H.s₀_le
  have hs : 9 / 10 ≤ s₀ := by linarith
  have hconv : Convex ℝ {z : V | 3 / 4 * dist z gm - ⟪s₀⁻¹ • gm, z⟫ ≤ -s₀} := by
    have h1 : ConvexOn ℝ univ fun z : V => 3 / 4 * dist z gm - ⟪s₀⁻¹ • gm, z⟫ :=
      ((convexOn_dist gm convex_univ).smul (by norm_num : (0 : ℝ) ≤ 3 / 4)).sub ((innerₗ V (s₀⁻¹ • gm)).concaveOn convex_univ)
    simpa using h1.convex_le (-s₀)
  have hg : gm ∈ {z : V | 3 / 4 * dist z gm - ⟪s₀⁻¹ • gm, z⟫ ≤ -s₀} := by
    simp only [mem_ofPred_eq, dist_self, real_inner_smul_left, real_inner_self_eq_norm_sq, H.norm_gm]
    have : s₀⁻¹ * s₀ ^ 2 = s₀ := by field_simp
    linarith
  have hx : x ∈ {z : V | 3 / 4 * dist z gm - ⟪s₀⁻¹ • gm, z⟫ ≤ -s₀} := by
    have h1 : dist x gm ≤ (1 - s₀) + ρ / 100 := by
      have h2 := dist_triangle x (s₀ • x) gm
      rw [dist_comm (s₀ • x) gm, dist_eq_norm gm] at h2
      have h3 : dist x (s₀ • x) = 1 - s₀ := by
        rw [dist_eq_norm, show x - s₀ • x = (1 - s₀) • x by rw [sub_smul, one_smul], norm_smul, H.norm_x, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith [H.near_gm]
    have h4 : ‖gm - s₀ • x‖ ^ 2 = s₀ ^ 2 - 2 * (s₀ * ⟪gm, x⟫) + s₀ ^ 2 := by
      rw [norm_sub_sq_real, H.norm_gm, norm_smul, H.norm_x, real_inner_smul_right, mul_one, Real.norm_eq_abs, sq_abs]
    have h5 : ‖gm - s₀ • x‖ ^ 2 ≤ (ρ / 100) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) H.near_gm 2
    have h6 : 1 - ρ / 100 ≤ s₀⁻¹ * ⟪gm, x⟫ := by
      rw [inv_mul_eq_div, le_div_iff₀ (by linarith)]
      have h7 : s₀ * s₀ - (ρ / 100) ^ 2 / 2 ≤ s₀ * ⟪gm, x⟫ := by nlinarith
      refine le_of_mul_le_mul_left (?_ : s₀ * _ ≤ s₀ * _) (by linarith : 0 < s₀)
      have h8 : 81 / 100 * ρ ≤ s₀ * s₀ * ρ := mul_le_mul_of_nonneg_right (by nlinarith) hρ.le
      nlinarith [mul_pos hρ hρ]
    simp only [mem_ofPred_eq, real_inner_smul_left]
    linarith
  have h := hconv.segment_subset hx hg hz
  simp only [mem_ofPred_eq] at h
  have h1 : ⟪s₀⁻¹ • gm, z⟫ ≤ ‖z‖ := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [norm_smul, H.norm_gm, norm_inv, Real.norm_eq_abs, abs_of_nonneg (by linarith), inv_mul_cancel₀ (by linarith), one_mul]
  linarith

end Config
end ChargeContinuity.Q3
