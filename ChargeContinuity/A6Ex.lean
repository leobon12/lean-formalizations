import ChargeContinuity.A6Defs
import ChargeContinuity.SkelPDef

/-!
# `StA6`, part 3: the weights exist (so `IsBdyWeight` is not empty)

For a ball or a round annulus `U`, every exponent `p ≥ 0` and every compact plateau `Pl ⊂ U` there is a weight as in (1.3). It is a function of the clearance, so on a ball it is radial.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology PositiveQMetric NonposCharge StrongConfluence
open ChargeContinuity.Skel (IsBdyWeight IsDom oband)
open HigherDimLQGMetric (ann)

namespace ChargeContinuity.A6
variable {d : ℕ} {U K : Set (Space d)} {p a b R : ℝ} {x z : Space d} {Pl : Set (Space d)}

/-- a weight which is a function of the clearance, for every open `U ≠ ℝ^d` whose clearance is smooth near the boundary -/
theorem exists_weight_of_smooth {ε₀ : ℝ} (hU : IsOpen U) (hne : (Uᶜ).Nonempty) (hε : 0 < ε₀) (hε1 : ε₀ ≤ 1) (hp : 0 ≤ p)
    (hs : ∀ x ∈ U, clr U x < ε₀ → ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (clr U) x) (hPl : Pl ⊆ core U ε₀) :
    ∃ w : Space d → ℝ, IsBdyWeight U w p Pl ∧ ∀ x y, clr U x = clr U y → w x = w y := by
  let w : Space d → ℝ := fun x => 1 + Real.smoothTransition (3 - 4 * (clr U x / ε₀)) * (clr U x ^ (-p) - 1)
  have h1 : ∀ x, 3 / 4 * ε₀ ≤ clr U x → w x = 1 := fun x hx => by
    have h2 : 3 / 4 ≤ clr U x / ε₀ := (le_div_iff₀ hε).2 hx
    have h3 : Real.smoothTransition (3 - 4 * (clr U x / ε₀)) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp only [w, h3, zero_mul, add_zero]
  refine ⟨w, ⟨fun x hx => ContDiffAt.contDiffWithinAt ?_, fun x hx => ?_, fun x hx => h1 x (by linarith [show ε₀ ≤ clr U x from hPl hx]), ε₀ / 2, half_pos hε, fun x hx hxε => ?_⟩, fun x y h => ?_⟩
  · have h0 := clr_pos hU hne hx
    rcases lt_or_ge (clr U x) ε₀ with h2 | h2
    · have h3 := hs x hx h2
      exact contDiffAt_const.add ((Real.smoothTransition.contDiffAt.comp x (contDiffAt_const.sub (contDiffAt_const.mul (h3.div_const _)))).mul
        ((h3.rpow_const_of_ne h0.ne').sub contDiffAt_const))
    · have h3 : w =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [(continuous_clr U).continuousAt.eventually (lt_mem_nhds (show 3 / 4 * ε₀ < clr U x by linarith))] with y hy using h1 y hy.le
      exact contDiffAt_const.congr_of_eventuallyEq h3
  · rcases lt_or_ge (clr U x) ε₀ with h2 | h2
    · have h3 : 1 ≤ clr U x ^ (-p) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (clr_pos hU hne hx) (h2.le.trans hε1) (by linarith)
      have h4 := Real.smoothTransition.nonneg (3 - 4 * (clr U x / ε₀))
      change 1 ≤ 1 + _ * _
      nlinarith [mul_nonneg h4 (sub_nonneg.2 h3)]
    · exact (h1 x (by linarith)).ge
  · have h2 : clr U x / ε₀ ≤ 1 / 2 := (div_le_iff₀ hε).2 (by linarith [show clr U x < ε₀ / 2 from hxε])
    have h3 : Real.smoothTransition (3 - 4 * (clr U x / ε₀)) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp only [w, h3, one_mul]; ring
  · simp only [w, h]

theorem exists_dir [NeZero d] (x : Space d) : ∃ e : Space d, ‖e‖ = 1 ∧ x = ‖x‖ • e := by
  by_cases hx : x = 0
  · refine ⟨EuclideanSpace.single 0 1, by simp, by simp [hx]⟩
  · have h : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    exact ⟨‖x‖⁻¹ • x, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h], by rw [smul_smul, mul_inv_cancel₀ h, one_smul]⟩

/-- the point at distance `r` from `z` in the direction of `x` -/
theorem exists_radial [NeZero d] (z x : Space d) {r : ℝ} (hr : 0 ≤ r) : ∃ y : Space d, ‖y - z‖ = r ∧ dist x y = |‖x - z‖ - r| := by
  obtain ⟨e, he, h⟩ := exists_dir (x - z)
  refine ⟨z + r • e, by rw [add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_of_nonneg hr], ?_⟩
  rw [dist_eq_norm, show x - (z + r • e) = (‖x - z‖ - r) • e by rw [sub_smul, ← h]; abel, norm_smul, he, mul_one, Real.norm_eq_abs]

theorem clr_ball [NeZero d] (z : Space d) (hR : 0 < R) (hx : x ∈ Metric.ball z R) : clr (Metric.ball z R) x = R - ‖x - z‖ := by
  rw [mem_ball_iff_norm] at hx
  obtain ⟨y, h1, h2⟩ := exists_radial z x hR.le
  have hy : y ∈ (Metric.ball z R)ᶜ := by rw [mem_compl_iff, mem_ball_iff_norm, h1]; exact lt_irrefl _
  refine le_antisymm ((Metric.infDist_le_dist_of_mem hy).trans_eq ?_) ((Metric.le_infDist ⟨y, hy⟩).2 fun q hq => ?_)
  · rw [h2, abs_sub_comm, abs_of_pos (sub_pos.2 hx)]
  · rw [mem_compl_iff, mem_ball_iff_norm, not_lt] at hq
    rw [dist_eq_norm]
    linarith [norm_sub_le_norm_sub_add_norm_sub q x z, norm_sub_rev x q]

theorem clr_ann [NeZero d] (z : Space d) (ha : 0 < a) (hx : x ∈ ann z a b) : clr (ann z a b) x = min (‖x - z‖ - a) (b - ‖x - z‖) := by
  have hx1 : a < ‖x - z‖ := hx.1
  have hx2 : ‖x - z‖ < b := hx.2
  obtain ⟨y, h1, h2⟩ := exists_radial z x ha.le
  obtain ⟨y', h1', h2'⟩ := exists_radial z x ((ha.trans hx1).trans hx2).le
  have hy : y ∈ (ann z a b)ᶜ := fun h => absurd (show a < ‖y - z‖ from h.1) (by rw [h1]; exact lt_irrefl _)
  have hy' : y' ∈ (ann z a b)ᶜ := fun h => absurd (show ‖y' - z‖ < b from h.2) (by rw [h1']; exact lt_irrefl _)
  refine le_antisymm (le_min ((Metric.infDist_le_dist_of_mem hy).trans_eq ?_) ((Metric.infDist_le_dist_of_mem hy').trans_eq ?_)) ((Metric.le_infDist ⟨y, hy⟩).2 fun q hq => ?_)
  · rw [h2, abs_of_pos (sub_pos.2 hx1)]
  · rw [h2', abs_sub_comm, abs_of_pos (sub_pos.2 hx2)]
  · rw [dist_eq_norm]
    have h3 := norm_sub_le_norm_sub_add_norm_sub q x z
    have h4 := norm_sub_le_norm_sub_add_norm_sub x q z
    rw [norm_sub_rev q x] at h3
    by_cases h5 : a < ‖q - z‖
    · have h6 : b ≤ ‖q - z‖ := not_lt.1 fun h6 => hq ⟨h5, h6⟩
      exact (min_le_right _ _).trans (by linarith)
    · exact (min_le_left _ _).trans (by linarith [not_lt.1 h5])

theorem contDiffAt_norm_sub (z : Space d) (hx : x ≠ z) : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => ‖y - z‖) x :=
  (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 hx)

/-- **Balls**: the weight exists for every compact plateau and every `p ≥ 0`, and is radial. -/
theorem exists_weight_ball [NeZero d] (z : Space d) (hR : 0 < R) (hp : 0 ≤ p) (hPl : IsCompact Pl) (hsub : Pl ⊆ Metric.ball z R) :
    ∃ w : Space d → ℝ, IsBdyWeight (Metric.ball z R) w p Pl ∧ ∀ x y : Space d, ‖x - z‖ = ‖y - z‖ → w x = w y := by
  obtain ⟨y₀, h1, -⟩ := exists_radial z z hR.le
  have hne : ((Metric.ball z R)ᶜ).Nonempty := ⟨y₀, by rw [mem_compl_iff, mem_ball_iff_norm, h1]; exact lt_irrefl _⟩
  obtain ⟨κ, hκ, hK⟩ := exists_core (fun x hx => clr_pos Metric.isOpen_ball hne hx) hPl hsub
  have hs : ∀ x ∈ Metric.ball z R, clr (Metric.ball z R) x < min 1 (min κ R) → ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (clr (Metric.ball z R)) x := fun x hx hlt => by
    have h2 : x ≠ z := by
      rintro rfl
      rw [clr_ball x hR hx, sub_self, norm_zero, sub_zero] at hlt
      exact absurd (hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))) (lt_irrefl _)
    refine (contDiffAt_const.sub (contDiffAt_norm_sub z h2)).congr_of_eventuallyEq (f := fun y => R - ‖y - z‖) ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy using clr_ball z hR hy
  obtain ⟨w, hw, hr⟩ := exists_weight_of_smooth (p := p) (ε₀ := min 1 (min κ R)) Metric.isOpen_ball hne (by positivity) (min_le_left _ _) hp hs
    (hK.trans (core_anti ((min_le_right _ _).trans (min_le_left _ _))))
  refine ⟨w, hw, fun x y h => hr x y ?_⟩
  by_cases hx : x ∈ Metric.ball z R
  · have hy : y ∈ Metric.ball z R := by rw [mem_ball_iff_norm] at hx ⊢; rwa [← h]
    rw [clr_ball z hR hx, clr_ball z hR hy, h]
  · have hy : y ∉ Metric.ball z R := by rw [mem_ball_iff_norm] at hx ⊢; rwa [← h]
    rw [clr, clr, Metric.infDist_zero_of_mem hx, Metric.infDist_zero_of_mem hy]

/-- **Round annuli.** -/
theorem exists_weight_ann [NeZero d] (z : Space d) (ha : 0 < a) (hab : a < b) (hp : 0 ≤ p) (hPl : IsCompact Pl) (hsub : Pl ⊆ ann z a b) :
    ∃ w : Space d → ℝ, IsBdyWeight (ann z a b) w p Pl := by
  have hc : Continuous fun x : Space d => ‖x - z‖ := (continuous_id.sub continuous_const).norm
  have hU : IsOpen (ann z a b) := (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  have hne : ((ann z a b)ᶜ).Nonempty := ⟨z, fun h => by have h1 : a < ‖z - z‖ := h.1
                                                        rw [sub_self, norm_zero] at h1; linarith⟩
  obtain ⟨κ, hκ, hK⟩ := exists_core (fun x hx => clr_pos hU hne hx) hPl hsub
  have h0 : 0 < (b - a) / 2 := by linarith
  have hs : ∀ x ∈ ann z a b, clr (ann z a b) x < min 1 (min κ ((b - a) / 2)) → ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (clr (ann z a b)) x := fun x hx hlt => by
    have hx1 : a < ‖x - z‖ := hx.1
    have h2 : x ≠ z := by rintro rfl; rw [sub_self, norm_zero] at hx1; linarith
    have h3 := contDiffAt_norm_sub z h2
    have hlt' : min (‖x - z‖ - a) (b - ‖x - z‖) < (b - a) / 2 := by
      rw [← clr_ann z ha hx]; exact hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rcases lt_or_ge (‖x - z‖ - a) (b - ‖x - z‖) with h4 | h4
    · refine (h3.sub contDiffAt_const).congr_of_eventuallyEq (f := fun y => ‖y - z‖ - a) ?_
      filter_upwards [hU.mem_nhds hx, (isOpen_lt (hc.sub continuous_const) (continuous_const.sub hc)).mem_nhds h4] with y hy h5
      rw [clr_ann z ha hy]; exact min_eq_left (le_of_lt h5)
    · rw [min_eq_right h4] at hlt'
      have h5 : b - ‖x - z‖ < ‖x - z‖ - a := by linarith
      refine (contDiffAt_const.sub h3).congr_of_eventuallyEq (f := fun y => b - ‖y - z‖) ?_
      filter_upwards [hU.mem_nhds hx, (isOpen_lt (continuous_const.sub hc) (hc.sub continuous_const)).mem_nhds h5] with y hy h6
      rw [clr_ann z ha hy]; exact min_eq_right (le_of_lt h6)
  obtain ⟨w, hw, -⟩ := exists_weight_of_smooth (p := p) (ε₀ := min 1 (min κ ((b - a) / 2))) hU hne (by positivity) (min_le_left _ _) hp hs
    (hK.trans (core_anti ((min_le_right _ _).trans (min_le_left _ _))))
  exact ⟨w, hw⟩

/-- the domains used in the proof are open and bounded -/
theorem isDom_isOpen (h : IsDom U) : IsOpen U ∧ Bornology.IsBounded U := by
  rcases h with ⟨z, r, -, rfl⟩ | ⟨z, r, a, b, -, -, -, rfl⟩
  · exact ⟨Metric.isOpen_ball, Metric.isBounded_ball⟩
  · have hc : Continuous fun x : Space d => ‖x - z‖ := (continuous_id.sub continuous_const).norm
    refine ⟨(isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const), (Metric.isBounded_ball (x := z) (r := r * b)).subset fun x hx => ?_⟩
    rw [mem_ball_iff_norm]; exact hx.2

/-- **The weights of (1.3) exist** for every ball and every round annulus, every compact plateau and every exponent `p ≥ 0`. -/
theorem exists_weight [NeZero d] (h : IsDom U) (hp : 0 ≤ p) (hPl : IsCompact Pl) (hsub : Pl ⊆ U) : ∃ w : Space d → ℝ, IsBdyWeight U w p Pl := by
  rcases h with ⟨z, r, hr, rfl⟩ | ⟨z, r, a, b, hr, ha, hab, rfl⟩
  · obtain ⟨w, hw, -⟩ := exists_weight_ball z hr hp hPl hsub; exact ⟨w, hw⟩
  · exact exists_weight_ann z (mul_pos hr ha) (mul_lt_mul_of_pos_left hab hr) hp hPl hsub

end ChargeContinuity.A6
