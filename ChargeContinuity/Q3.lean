import ChargeContinuity.Q3Side
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Layout of the corridors

Main results: `layout` (explicit sets), `exists_layout`, `Layout.crossing`, `Layout.crossing'` (in `Q3Defs`), `Layout.isCompact_closure`, the cones `Config.inner_cone_m`, `Config.outer_cone_m` (and `_p`), and the test `config_example`.
-/

set_option autoImplicit false
open Set Metric
open scoped RealInnerProductSpace

namespace ChargeContinuity.Q3

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {e₁ e₂ : V} {a₁ ρ s₀ : ℝ} {x y gm gp o pm pp : V} {r' h₀ aS : ℝ}

/-- One side of `O₂`: a tube about the lead and the entrance ball. -/
def side (e₁ g p : V) (w R : ℝ) : Set V := thickening w (lead e₁ g p) ∪ ball g R

theorem isOpen_side (e₁ g p : V) (w R : ℝ) : IsOpen (side e₁ g p w R) := isOpen_thickening.union isOpen_ball

/-- `O₁`: narrower sides and a smaller central ball. -/
noncomputable def inner₁ (e₁ gm gp o pm pp : V) (ρ r' h₀ aS : ℝ) : Set V :=
  side e₁ gm pm (2 * width h₀ aS ρ) (ρ / 4) ∪ side (-e₁) gp pp (2 * width h₀ aS ρ) (ρ / 4) ∪ ball o (r' - aS / 4)

theorem width_le_h₀ : 40 * width h₀ aS ρ ≤ h₀ := by unfold width; linarith [min_le_left h₀ (min aS ρ)]
theorem width_le_aS : 40 * width h₀ aS ρ ≤ aS := by unfold width; linarith [(min_le_right h₀ (min aS ρ)).trans (min_le_left _ _)]
theorem width_le_ρ : 40 * width h₀ aS ρ ≤ ρ := by unfold width; linarith [(min_le_right h₀ (min aS ρ)).trans (min_le_right _ _)]
theorem width_pos (h1 : 0 < h₀) (h2 : 0 < aS) (h3 : 0 < ρ) : 0 < width h₀ aS ρ := by unfold width; positivity

/-- Enlarging a side by `δ`. -/
theorem side_enlarge {g p z u : V} {w R w' R' δ : ℝ} (hz : z ∈ side e₁ g p w R) (hd : dist u z < δ) (hw : w + δ ≤ w') (hR : R + δ ≤ R') : u ∈ side e₁ g p w' R' := by
  rcases hz with hz | hz
  · obtain ⟨v, hv, hvz⟩ := mem_thickening_iff.1 hz
    exact .inl (mem_thickening_iff.2 ⟨v, hv, by linarith [dist_triangle u z v]⟩)
  · exact .inr (mem_ball.2 (by linarith [dist_triangle u z g, mem_ball.1 hz]))

theorem lead_subset_side {g p : V} {w R : ℝ} (hw : 0 < w) : lead e₁ g p ⊆ side e₁ g p w R := fun _ hz => .inl (self_subset_thickening hw _ hz)

omit [InnerProductSpace ℝ V] in
/-- `cthickening w A ⊆ B` if every point of `A` has the `2w`-ball in `B`. -/
theorem cthickening_subset_of {A B : Set V} {w : ℝ} (hw : 0 < w) (h : ∀ z ∈ A, ∀ u, dist u z < 2 * w → u ∈ B) : cthickening w A ⊆ B := by
  intro u hu
  obtain ⟨z, hz, hd⟩ := mem_thickening_iff.1 (cthickening_subset_thickening' (by linarith : 0 < 2 * w) (by linarith : w < 2 * w) A hu)
  exact h z hz u hd

namespace Config
variable (H : Config e₁ e₂ a₁ ρ s₀ x y gm gp o pm pp r' h₀ aS)
include H

theorem width_pos : 0 < width h₀ aS ρ := Q3.width_pos H.h₀_pos H.aS_pos H.ρ_pos

/-- **The position of the left side.** Either far from the trial ball and to the left of the axis, or near the horizontal segment. -/
theorem side_coord {z : V} (hz : z ∈ side e₁ gm pm (4 * width h₀ aS ρ) (ρ / 2)) :
    (⟪e₁, z⟫ < 0 ∧ ⟪e₁, z⟫ - ⟪e₂, z⟫ / 2 < -(27 / 100)) ∨ (⟪e₁, z⟫ < ⟪e₁, pm⟫ + h₀ / 4 ∧ -(13 / 100) < ⟪e₁, z⟫ ∧ 31 / 100 < ⟪e₂, z⟫ ∧ ⟪e₂, z⟫ < 35 / 100) := by
  have hw1 := width_le_h₀ (h₀ := h₀) (aS := aS) (ρ := ρ)
  have hw2 := width_le_ρ (h₀ := h₀) (aS := aS) (ρ := ρ)
  have hρ := H.ρ_pos
  have hρ' := H.ρ_le
  have key : ∀ u, dist z u < ρ / 2 → u ∈ segment ℝ gm (corner e₁ pm) → ⟪e₁, z⟫ < 0 ∧ ⟪e₁, z⟫ - ⟪e₂, z⟫ / 2 < -(27 / 100) := fun u hd hu => by
    have h1 := abs_le.1 (coord_sub H.norm_e₁ z u)
    have h2 := abs_le.1 (coord_sub H.norm_e₂ z u)
    have h3 := H.seg₁_coord hu
    exact ⟨by linarith [h1.2, h3.1], by linarith [h1.2, h2.1, h3.2]⟩
  rcases hz with hz | hz
  · obtain ⟨u, hu | hu, hd⟩ := mem_thickening_iff.1 hz
    · exact .inl (key u (by linarith) hu)
    · right
      have h1 := abs_le.1 (coord_sub H.norm_e₁ z u)
      have h2 := abs_le.1 (coord_sub H.norm_e₂ z u)
      have h3 := H.seg₂_coord hu
      have h4 := H.ball_coord H.pm_mem
      have h5 := H.pm_mem
      exact ⟨by linarith [h1.2, h3.1, H.h₀_pos], by linarith [h1.1, h3.2.1], by linarith [h2.1, h3.2.2], by linarith [h2.2, h3.2.2]⟩
  · exact .inl (key gm (mem_ball.1 hz) (left_mem_segment ℝ _ _))

theorem side_hole {z : V} (hz : z ∈ side e₁ gm pm (4 * width h₀ aS ρ) (ρ / 2)) : 1 / 10 < ‖z‖ := by
  have h1 := abs_le.1 (coord_le H.norm_e₁ z)
  have h2 := abs_le.1 (coord_le H.norm_e₂ z)
  rcases H.side_coord hz with h | h
  · linarith [h.2, h1.1, h2.2]
  · linarith [h.2.2.1, h2.2]

theorem side_inside {z : V} (hz : z ∈ side e₁ gm pm (4 * width h₀ aS ρ) (ρ / 2)) : ‖z‖ < 1 - 8 * ρ := by
  have hw2 := width_le_ρ (h₀ := h₀) (aS := aS) (ρ := ρ)
  have hρ := H.ρ_pos
  have hs := H.s₀_le
  have key : ∀ u, dist z u < ρ / 2 → ‖u‖ ≤ s₀ → ‖z‖ < 1 - 8 * ρ := fun u hd hu => by
    have : ‖z‖ ≤ ‖z - u‖ + ‖u‖ := by simpa using norm_add_le (z - u) u
    rw [← dist_eq_norm] at this; linarith
  rcases hz with hz | hz
  · obtain ⟨u, hu, hd⟩ := mem_thickening_iff.1 hz
    exact key u (by linarith) (by linarith [H.lead_depth hu, dist_nonneg (x := u) (y := gm)])
  · exact key gm (mem_ball.1 hz) H.norm_gm.le

theorem side_overlap {z : V} (hz : z ∈ side e₁ gm pm (4 * width h₀ aS ρ) (ρ / 2)) (hz' : z ∈ closedBall o r') : ⟪e₁, z⟫ < ⟪e₁, pm⟫ + h₀ / 2 := by
  have hb := H.ball_coord hz'
  rcases H.side_coord hz with h | h
  · linarith [h.2]
  · linarith [h.1, H.h₀_pos]

theorem side_disjoint : Disjoint (side e₁ gm pm (4 * width h₀ aS ρ) (ρ / 2)) (side (-e₁) gp pp (4 * width h₀ aS ρ) (ρ / 2)) := by
  rw [Set.disjoint_left]
  intro z h1 h2
  have h3 := H.side_coord h1
  have h4 := H.symm.side_coord h2
  simp only [inner_neg_left] at h4
  have h5 := H.h₀_lt
  have h6 := H.h₀_pos
  have h7 := H.ball_coord H.pm_mem
  have h8 := H.ball_coord H.pp_mem
  rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4
  · linarith [h3.1, h4.1]
  · linarith [h3.2, h4.1, h4.2.2.2]
  · linarith [h3.1, h4.2, h3.2.2.2]
  · linarith [h3.1, h4.1]

theorem entrance_disjoint : ball gm (ρ / 2) ⊆ side e₁ gm pm (4 * width h₀ aS ρ) (ρ / 2) \ closedBall o r' := by
  refine fun z hz => ⟨.inr hz, fun hz' => ?_⟩
  have h1 := abs_le.1 (coord_sub H.norm_e₁ z gm)
  have h2 := abs_le.1 (coord_sub H.norm_e₂ z gm)
  have hb := H.ball_coord hz'
  linarith [H.gm_coord.2, h1.2, h2.1, mem_ball.1 hz, H.ρ_le]

theorem tube : cthickening (width h₀ aS ρ) (lead e₁ gm pm) ⊆ side e₁ gm pm (2 * width h₀ aS ρ) (ρ / 4) :=
  cthickening_subset_of H.width_pos fun z hz _ hu => .inl (mem_thickening_iff.2 ⟨z, hz, hu⟩)

theorem side_mono : side e₁ gm pm (2 * width h₀ aS ρ) (ρ / 4) ⊆ side e₁ gm pm (4 * width h₀ aS ρ) (ρ / 2) :=
  union_subset_union (thickening_mono (by linarith [H.width_pos]) _) (ball_subset_ball (by linarith [H.ρ_pos]))

end Config

/-- **`StQ3`, with explicit sets.** -/
theorem layout (H : Config e₁ e₂ a₁ ρ s₀ x y gm gp o pm pp r' h₀ aS) :
    Layout e₁ ρ s₀ gm gp o pm pp r' h₀ aS (inner₁ e₁ gm gp o pm pp ρ r' h₀ aS) (side e₁ gm pm (4 * width h₀ aS ρ) (ρ / 2)) (side (-e₁) gp pp (4 * width h₀ aS ρ) (ρ / 2)) (ball o (r' - aS / 5)) := by
  have hw := H.width_pos
  have hw1 := width_le_aS (h₀ := h₀) (aS := aS) (ρ := ρ)
  have hw2 := width_le_ρ (h₀ := h₀) (aS := aS) (ρ := ρ)
  have ha := H.aS_pos
  have hρ := H.ρ_pos
  have hO : ball o (r' - aS / 5) ⊆ closedBall o r' := ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hcent : ∀ z ∈ closedBall o r', 3 / 10 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 / 5 := fun z hz => by
    have h1 := H.ball_coord hz
    have h2 := abs_le.1 (coord_le H.norm_e₂ z)
    exact ⟨by linarith [h1.2.2.1, h2.2], by linarith [h1.2.2.2.2]⟩
  exact
  { isOpen_O₁ := ((isOpen_side _ _ _ _ _).union (isOpen_side _ _ _ _ _)).union isOpen_ball
    isOpen_Om := isOpen_side _ _ _ _ _
    isOpen_Op := isOpen_side _ _ _ _ _
    O₀_eq := rfl
    O₀_closed := closedBall_subset_ball (by linarith)
    gap := cthickening_subset_of hw fun z hz u hd => by
      rcases hz with (hz | hz) | hz
      · exact .inl (.inl (side_enlarge hz hd (by linarith) (by linarith)))
      · exact .inl (.inr (side_enlarge hz hd (by linarith) (by linarith)))
      · exact .inr (mem_ball.2 (by linarith [dist_triangle u z o, mem_ball.1 hz]))
    hole := fun z hz => by
      rcases hz with (hz | hz) | hz
      exacts [H.side_hole hz, H.symm.side_hole hz, by linarith [(hcent z (hO hz)).1]]
    inside := fun z hz => by
      rcases hz with (hz | hz) | hz
      exacts [H.side_inside hz, H.symm.side_inside hz, by linarith [(hcent z (hO hz)).2, H.ρ_le]]
    disjoint := H.side_disjoint
    overlap_m := fun z hz => H.side_overlap hz.1 (ball_subset_closedBall hz.2)
    overlap_p := fun z hz => by
      have := H.symm.side_overlap hz.1 (ball_subset_closedBall hz.2)
      simp only [inner_neg_left] at this; linarith
    tube_m := fun z hz => ⟨.inl (.inl (H.tube hz)), H.side_mono (H.tube hz)⟩
    tube_p := fun z hz => ⟨.inl (.inr (H.symm.tube hz)), H.symm.side_mono (H.symm.tube hz)⟩
    center := cthickening_subset_of hw fun z hz u hd => by
      have := dist_triangle u z o
      have h1 := mem_closedBall.1 hz
      exact ⟨.inr (mem_ball.2 (by linarith)), mem_ball.2 (by linarith)⟩
    entrance_m := fun z hz => ⟨.inl (.inl (.inr hz)), .inr (ball_subset_ball (by linarith) hz)⟩
    entrance_p := fun z hz => ⟨.inl (.inr (.inr hz)), .inr (ball_subset_ball (by linarith) hz)⟩
    entrance_m' := H.entrance_disjoint
    entrance_p' := H.symm.entrance_disjoint
    slab_m := fun z hz z' hz' => H.lead_slab hz hz'
    slab_p := fun z hz z' hz' => H.symm.lead_slab hz (by rwa [slab_neg])
    depth_m := fun z hz => H.lead_depth hz
    depth_p := fun z hz => H.symm.lead_depth hz
    depth_center := hcent }

/-- **`StQ3`.** -/
theorem exists_layout (H : Config e₁ e₂ a₁ ρ s₀ x y gm gp o pm pp r' h₀ aS) : ∃ O₁ Om Op O₀ : Set V, Layout e₁ ρ s₀ gm gp o pm pp r' h₀ aS O₁ Om Op O₀ :=
  ⟨_, _, _, _, layout H⟩

/-- `O₁ ⋐ O₂`: the closure of `O₁` is compact and lies in `O₂`. -/
theorem Layout.isCompact_closure [ProperSpace V] {O₁ Om Op O₀ : Set V} (L : Layout e₁ ρ s₀ gm gp o pm pp r' h₀ aS O₁ Om Op O₀) :
    IsCompact (closure O₁) ∧ closure O₁ ⊆ Om ∪ Op ∪ O₀ := by
  have h1 : closure O₁ ⊆ Om ∪ Op ∪ O₀ := (closure_subset_cthickening _ _).trans L.gap
  refine ⟨(isBounded_ball (x := (0 : V)) (r := 1 - 8 * ρ)).subset (fun z hz => ?_) |>.isCompact_closure, h1⟩
  rw [mem_ball_zero_iff]; exact L.inside z (h1 (subset_closure hz))

/-! ### Cones about the inner and the outer axes (used by `StQ4`) -/

namespace Config
variable (H : Config e₁ e₂ a₁ ρ s₀ x y gm gp o pm pp r' h₀ aS)
include H

/-- Points of the cone of aperture `1/10` about the left lead: `|z| - s₀ ≤ -(1/6)|z - g₋|`. -/
theorem inner_cone_m {u z : V} (hu : u ∈ lead e₁ gm pm) (hz : dist z u ≤ 1 / 10 * dist u gm) : ‖z‖ - s₀ ≤ -(1 / 6) * dist z gm := by
  have h1 := H.lead_depth hu
  have h2 : ‖z‖ ≤ ‖z - u‖ + ‖u‖ := by simpa using norm_add_le (z - u) u
  rw [← dist_eq_norm] at h2
  linarith [dist_triangle z u gm, dist_nonneg (x := u) (y := gm)]

theorem inner_cone_p {u z : V} (hu : u ∈ lead (-e₁) gp pp) (hz : dist z u ≤ 1 / 10 * dist u gp) : ‖z‖ - s₀ ≤ -(1 / 6) * dist z gp := H.symm.inner_cone_m hu hz

/-- Points of the cone of aperture `1/10` with vertex `g₋` about the segment `[x, g₋]`: `|z| - s₀ ≥ (1/2)|z - g₋|`. -/
theorem outer_cone_m {u z : V} (hu : u ∈ segment ℝ x gm) (hz : dist z u ≤ 1 / 10 * dist u gm) : 1 / 2 * dist z gm ≤ ‖z‖ - s₀ := by
  have h1 := H.outer_depth hu
  have h2 : ‖u‖ ≤ ‖u - z‖ + ‖z‖ := by simpa using norm_add_le (u - z) z
  rw [← dist_eq_norm, dist_comm] at h2
  linarith [dist_triangle z u gm, dist_nonneg (x := u) (y := gm)]

theorem outer_cone_p {u z : V} (hu : u ∈ segment ℝ y gp) (hz : dist z u ≤ 1 / 10 * dist u gp) : 1 / 2 * dist z gp ≤ ‖z‖ - s₀ := H.symm.outer_cone_m hu hz

end Config

/-! ### Forms of the hypotheses -/

/-- The hypothesis `trial` from the inclusion of balls. -/
theorem trial_of_subset {c : V} {r R : ℝ} (hr : 0 < r) (hV : ∃ v : V, ‖v‖ = 1) (h : ball o r ⊆ ball c R) : ‖o - c‖ + r ≤ R := by
  obtain ⟨n, hn, hno⟩ : ∃ n : V, ‖n‖ = 1 ∧ o - c = ‖o - c‖ • n := by
    rcases eq_or_ne (o - c) 0 with h0 | h0
    · obtain ⟨v, hv⟩ := hV
      exact ⟨v, hv, by simp [h0]⟩
    · exact ⟨‖o - c‖⁻¹ • (o - c), by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)], by rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul]⟩
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  set t := r - min r ε / 2 with ht
  have hm : 0 < min r ε := lt_min hr hε
  have ht0 : 0 ≤ t := by linarith [min_le_left r ε]
  have h1 : o + t • n ∈ ball o r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_nonneg ht0]; linarith
  have h2 := mem_ball.1 (h h1)
  have h3 : o + t • n - c = (‖o - c‖ + t) • n := by rw [add_smul, ← hno]; abel
  rw [dist_eq_norm, h3, norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h2
  linarith [min_le_right r ε]

/-- The first coordinate in a rotated frame. -/
theorem coord_rot (O : V ≃ₗᵢ[ℝ] V) (e z : V) : ⟪O e, z⟫ = ⟪e, O.symm z⟫ := by
  rw [← O.inner_map_map e (O.symm z), O.apply_symm_apply]

/-- The rotated coordinate vectors `O e_i, O e_j` in `ℝ^d` are a frame as asked in `Config`. -/
theorem frame_space {d : ℕ} (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) {i j : Fin d} (hij : i ≠ j) :
    ‖O (EuclideanSpace.single i 1)‖ = 1 ∧ ‖O (EuclideanSpace.single j 1)‖ = 1 ∧ ⟪O (EuclideanSpace.single i (1 : ℝ)), O (EuclideanSpace.single j (1 : ℝ))⟫ = 0 := by
  refine ⟨by simp, by simp, ?_⟩
  rw [O.inner_map_map]
  simp [EuclideanSpace.inner_single_left, hij]

/-- **Test.** The hypotheses can be met for every position `(-a, c)`, `(a, c)` of the contacts on the unit circle, `0 < a ≤ 1`, `c ≥ 0` (also `c = 0`, and `a` as small as we like), in every dimension `≥ 2`. -/
theorem config_example (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0) {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hac : a ^ 2 + c ^ 2 = 1) :
    Config e₁ e₂ (2 * a) (a / 100) (1 - 10 * (a / 100)) (-a • e₁ + c • e₂) (a • e₁ + c • e₂) ((1 - 10 * (a / 100)) • (-a • e₁ + c • e₂)) ((1 - 10 * (a / 100)) • (a • e₁ + c • e₂))
      ((1 / 3 : ℝ) • e₂) ((1 / 3 : ℝ) • e₂ + (-(1 / 400) : ℝ) • e₁) ((1 / 3 : ℝ) • e₂ + (1 / 400 : ℝ) • e₁) (1 / 200) (1 / 1000) (1 / 400) := by
  have ha1 : a ≤ 1 := by nlinarith
  have hn : ∀ b : ℝ, b ^ 2 = a ^ 2 → ‖b • e₁ + c • e₂‖ = 1 := fun b hb => by
    have : ‖b • e₁ + c • e₂‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, h1, h2, real_inner_smul_left, real_inner_smul_right, h12, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]; linarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  have hX : ∀ b : ℝ, ⟪e₁, (1 / 3 : ℝ) • e₂ + b • e₁⟫ = b := fun b => by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h12, real_inner_self_eq_norm_sq, h1]; ring
  have hB : ∀ b : ℝ, |b| ≤ 1 / 200 → (1 / 3 : ℝ) • e₂ + b • e₁ ∈ closedBall ((1 / 3 : ℝ) • e₂) (1 / 200) := fun b hb => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, h1, mul_one]; exact hb
  have hs : ∀ v : V, ‖v‖ = 1 → ‖(1 - 10 * (a / 100)) • v‖ = 1 - 10 * (a / 100) := fun v hv => by
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  exact
  { norm_e₁ := h1
    norm_e₂ := h2
    orth := h12
    ρ_pos := by positivity
    ρ_le := by linarith
    ρ_le_a₁ := by linarith
    norm_x := hn _ (by ring)
    norm_y := hn _ rfl
    frame := ⟨a, c, by linarith, hc, by simp; positivity, by simp; positivity⟩
    le_s₀ := le_rfl
    s₀_le := by linarith
    norm_gm := hs _ (hn _ (by ring))
    norm_gp := hs _ (hn _ rfl)
    near_gm := by simp; positivity
    near_gp := by simp; positivity
    trial := by simp; norm_num
    pm_mem := hB _ (by norm_num [abs_le])
    pp_mem := hB _ (by norm_num [abs_le])
    h₀_pos := by norm_num
    h₀_lt := by rw [hX, hX]; norm_num
    aS_pos := by norm_num }

end ChargeContinuity.Q3
