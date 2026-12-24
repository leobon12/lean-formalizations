import ChargeContinuity.A6Clear

/-!
# `StA6`, part 7: size and logarithmic derivative of the weight, the second half of (1.3)

* `weight_le`: `w ≤ C d_U^{-p}` on `U`.
* `log_weight_lip`: `|log w(x) - log w(y)| ≤ C |x-y| / d_U(x)` for `|x-y| ≤ d_U(x)/2`. This is `|∇ log w| ≤ C d_U^{-1}` in the form in which it is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology PositiveQMetric NonposCharge StrongConfluence
open ChargeContinuity.Skel (IsBdyWeight)

namespace ChargeContinuity.A6
variable {d : ℕ} {U : Set (Space d)} {w : Space d → ℝ} {p : ℝ} {Pl : Set (Space d)}

/-- a bounded set has bounded clearance -/
theorem exists_clr_le (hbd : Bornology.IsBounded U) : ∃ R : ℝ, 1 ≤ R ∧ ∀ x ∈ U, clr U x ≤ R := by
  obtain ⟨R, hR⟩ := (hbd.isCompact_closure.image (continuous_clr U)).bddAbove
  exact ⟨max R 1, le_max_right _ _, fun x hx => (hR (mem_image_of_mem _ (subset_closure hx))).trans (le_max_left _ _)⟩

/-- **`w ≤ C d_U^{-p}`** on `U` -/
theorem weight_le (hU : IsOpen U) (hbd : Bornology.IsBounded U) (hw : IsBdyWeight U w p Pl) (hp : 0 < p) : ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ U, w x ≤ C * clr U x ^ (-p) := by
  obtain ⟨ε, hε, hb⟩ := hw.boundary
  obtain ⟨R, hR, hclr⟩ := exists_clr_le hbd
  obtain ⟨B, hB⟩ := ((isCompact_core hbd hε).image_of_continuousOn ((bdy_cont hw).mono (core_subset hε))).bddAbove
  have hR0 : 0 < R ^ p := Real.rpow_pos_of_pos (by linarith) _
  refine ⟨max 1 (|B| * R ^ p), le_max_left _ _, fun x hx => ?_⟩
  have h0 := clr_pos' hU hp.ne' hw hx
  have h1 : 0 < clr U x ^ (-p) := Real.rpow_pos_of_pos h0 _
  rcases lt_or_ge (clr U x) ε with h | h
  · rw [hb x hx h]; exact le_mul_of_one_le_left h1.le (le_max_left _ _)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) h1.le)
    have h2 : (R ^ p)⁻¹ ≤ clr U x ^ (-p) := by rw [Real.rpow_neg h0.le]; exact inv_anti₀ (Real.rpow_pos_of_pos h0 _) (Real.rpow_le_rpow h0.le (hclr x hx) hp.le)
    calc w x ≤ |B| := (hB (mem_image_of_mem w h)).trans (le_abs_self B)
      _ = |B| * R ^ p * (R ^ p)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hR0.ne', mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **`|∇ log w| ≤ C d_U^{-1}`**, as a Lipschitz bound at distances below half the clearance -/
theorem log_weight_lip (hU : IsOpen U) (hbd : Bornology.IsBounded U) (hw : IsBdyWeight U w p Pl) (hp : 0 < p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ U, ∀ y : Space d, ‖x - y‖ ≤ clr U x / 2 → |Real.log (w x) - Real.log (w y)| ≤ C * ‖x - y‖ / clr U x := by
  obtain ⟨ε, hε, hb⟩ := hw.boundary
  obtain ⟨R, hR, hclr⟩ := exists_clr_le hbd
  have hε4 : 0 < ε / 4 := by positivity
  have hsm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => Real.log (w x)) U := hw.smooth.log fun x hx => ((bdy_pos hw) x hx).ne'
  have hfd : ContinuousOn (fderiv ℝ fun x => Real.log (w x)) U := hsm.continuousOn_fderiv_of_isOpen hU (by simp)
  obtain ⟨G, hG⟩ := (isCompact_core hbd hε4).exists_bound_of_continuousOn (hfd.mono (core_subset hε4))
  refine ⟨max 1 (max (2 * p) (|G| * R)), le_max_left _ _, fun x hx y hxy => ?_⟩
  set C : ℝ := max 1 (max (2 * p) (|G| * R))
  have h0 := clr_pos' hU hp.ne' hw hx
  have hz : ∀ z, ‖x - z‖ ≤ clr U x / 2 → clr U x / 2 ≤ clr U z := fun z hz => by linarith [clr_le_add U x z]
  have hy0 := hz y hxy
  have hyU : y ∈ U := mem_of_clr_pos ((half_pos h0).trans_le hy0)
  have hn := norm_nonneg (x - y)
  rcases lt_or_ge (clr U x) (ε / 2) with h | h
  · have h1 : clr U y ≤ clr U x + ‖x - y‖ := by rw [norm_sub_rev]; exact clr_le_add U y x
    have hy1 : 0 < clr U y := (half_pos h0).trans_le hy0
    rw [hb x hx (show clr U x < ε by linarith), hb y hyU (show clr U y < ε by linarith), Real.log_rpow h0, Real.log_rpow hy1, ← mul_sub, abs_mul, abs_neg, abs_of_pos hp]
    have key : ∀ a b : ℝ, 0 < a → clr U x / 2 ≤ a → 0 < b → b - a ≤ ‖x - y‖ → Real.log b - Real.log a ≤ 2 * ‖x - y‖ / clr U x := fun a b ha ha2 hb' hab => by
      rw [← Real.log_div hb'.ne' ha.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos hb' ha)).trans ?_
      rw [div_sub_one ha.ne', div_le_div_iff₀ ha h0]
      nlinarith [mul_le_mul_of_nonneg_right hab h0.le, mul_le_mul_of_nonneg_left ha2 hn]
    have h2 : |Real.log (clr U x) - Real.log (clr U y)| ≤ 2 * ‖x - y‖ / clr U x := by
      refine abs_sub_le_iff.2 ⟨key _ _ hy1 hy0 h0 (by linarith [clr_le_add U x y]), key _ _ h0 (by linarith) hy1 (by linarith)⟩
    refine (mul_le_mul_of_nonneg_left h2 hp.le).trans ?_
    rw [mul_div_assoc', div_le_div_iff_of_pos_right h0, ← mul_assoc, mul_comm p 2]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hn
  · have hseg : segment ℝ x y ⊆ core U (ε / 4) := fun z hzs => by
      have h1 : ‖x - z‖ ≤ ‖x - y‖ := by
        obtain ⟨θ, hθ, rfl⟩ := (segment_eq_image' ℝ x y ▸ hzs : z ∈ (fun θ : ℝ => x + θ • (y - x)) '' Icc 0 1)
        simp only
        rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hθ.1, norm_sub_rev y x]
        exact mul_le_of_le_one_left hn hθ.2
      have h2 := hz z (h1.trans hxy)
      change ε / 4 ≤ clr U z
      linarith
    have h1 := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun x => Real.log (w x)) (C := |G|)
      (fun z hzs => (hsm.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (core_subset hε4 (hseg hzs)))) (fun z hzs => (hG z (hseg hzs)).trans (le_abs_self G))
      (right_mem_segment ℝ x y) (left_mem_segment ℝ x y)
    rw [Real.norm_eq_abs] at h1
    refine h1.trans ?_
    rw [le_div_iff₀ h0]
    calc |G| * ‖x - y‖ * clr U x ≤ |G| * ‖x - y‖ * R := mul_le_mul_of_nonneg_left (hclr x hx) (by positivity)
      _ = |G| * R * ‖x - y‖ := by ring
      _ ≤ C * ‖x - y‖ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hn

end ChargeContinuity.A6
