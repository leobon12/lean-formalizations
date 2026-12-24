import ThickPoints.QhMotion
import ThickPoints.QhStepB

/-! # M7: one step of the frame -/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set PositiveQMetric

namespace ThickPoints.Qh

variable {m : ℕ}

theorem pt_zero (u : Space m) : pt u 0 = incl m u := by simp [pt]

theorem metric_eq (Ψ : Space (m + 1) → Space (m + 1)) (u : Space m) : metric Ψ u = Kf Ψ (incl m u) := by rw [metric, pt_zero]; rfl

theorem move_eq (w : Space m → ℝ) (τ γ : Space m → Space m) (κ : Space m → ℝ) (y : Space (m + 1)) :
    move w τ γ κ y = y + phi (incl m) (hor m) (ver m) (eT m) cutoff w τ γ κ y := rfl

theorem delta_eq (w : Space m → ℝ) (τ γ : Space m → Space m) (κ : Space m → ℝ) (u : Space m) :
    delta w τ γ κ u = Bpart (incl m) (hor m) (ver m) (eT m) τ γ κ u + ContinuousLinearMap.adjoint (Bpart (incl m) (hor m) (ver m) (eT m) τ γ κ u) +
      (ContinuousLinearMap.adjoint (Apart (incl m) (hor m) (ver m) (eT m) w u)).comp (Apart (incl m) (hor m) (ver m) (eT m) w u) := rfl

theorem cutoff_one (s : ℝ) (hs : |s| < 1) : cutoff s = 1 :=
  cutoff.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff, Real.norm_eq_abs]; exact hs.le)

theorem exists_cutoff_bound : ∃ c : ℝ, 1 ≤ c ∧ CkBound 4 (cutoff : ℝ → ℝ) c ∧ CkBound 4 (fun s => s * cutoff s) c := by
  obtain ⟨a, ha⟩ := exists_ckBound (f := cutoff) cutoff.contDiff cutoff.hasCompactSupport 4
  obtain ⟨b, hb⟩ := exists_ckBound (f := fun s => s * cutoff s) (contDiff_id.mul cutoff.contDiff) cutoff.hasCompactSupport.mul_left 4
  exact ⟨max 1 (max a b), le_max_left _ _, ha.mono le_rfl ((le_max_left _ _).trans (le_max_right _ _)), hb.mono le_rfl ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem mot_move {c W ω : ℝ} (hc1 : 1 ≤ c) (hc : CkBound 4 (cutoff : ℝ → ℝ) c) (hc' : CkBound 4 (fun s => s * cutoff s) c) (hW : 1 ≤ W) (hω : 0 < ω)
    (hsm : 40 * c * W * ω ≤ 1 / 4) {w : Space m → ℝ} {τ γ : Space m → Space m} {κ : Space m → ℝ} (h : MoveBound w τ γ κ W ω) :
    Mot (incl m) (ver m) (eT m) (phi (incl m) (hor m) (ver m) (eT m) cutoff w τ γ κ) w τ (Apart (incl m) (hor m) (ver m) (eT m) w)
      (Bpart (incl m) (hor m) (ver m) (eT m) τ γ κ) (40 * c * W) ω := by
  obtain ⟨hw, hτ, hγ, hκ⟩ := h
  have hs := split_std m
  have hcW : W ≤ c * W := le_mul_of_one_le_left (by linarith) hc1
  have hω1 : ω ≤ 1 := by nlinarith
  have hφ := phi_ckBound hs hc hc' hw hτ hγ hκ (by linarith) hω.le hω1
  have hg := (CkBound.gradient hw).1
  have h1 : W * ω ≤ 40 * c * W * ω := by gcongr; linarith
  have h2 : 3 * (W * ω ^ 2) ≤ 40 * c * W * ω ^ 2 := by rw [← mul_assoc]; gcongr; linarith
  have h3 : W * ω ^ 2 ≤ 40 * c * W * ω ^ 2 := by gcongr; linarith
  refine ⟨by linarith, hω, hsm, hφ, fun y hy => phi_dnn hs cutoff_one hw.1 hτ.1 hγ.1 hκ.1 hg hφ.1 hy, fun u => phi_deriv_zero hs cutoff_one hw.1 hτ.1 hγ.1 hκ.1 hg u,
    fun u => Apart_anti hs w u, (Bpart_ckBound hs hτ hγ hκ).mono le_rfl h2, fun u => ?_, hw.mono (by norm_num) h1, hτ.mono (by norm_num) h3⟩
  rw [phi, hs.t_i, hs.q_i, cutoff_one 0 (by simp)]
  simp

theorem frame_slab {Ψ : Space (m + 1) → Space (m + 1)} {H e e' b : ℝ} (h : Frame Ψ H e e' b) (hH : H ≤ 1) (he : e ≤ 1) : Slab (incl m) (ver m) Ψ H e e' := by
  have e1 : metric Ψ = fun u => Kf Ψ (incl m u) := funext (metric_eq Ψ)
  exact ⟨h.smooth, h.d2, h.d3, fun u => by rw [← metric_eq]; exact h.met u, fun u => by rw [← e1]; exact h.dmet u, hH, he⟩

/-- **M7**. -/
theorem main_M7 : StM7 := by
  intro m W _ hW
  obtain ⟨c, hc1, hc, hc'⟩ := exists_cutoff_bound
  set c₀ := 40 * c * W with hc₀
  have h40 : 40 ≤ c₀ := by nlinarith
  refine ⟨100 * c₀ ^ 2, by nlinarith, ?_⟩
  intro ω S lam H e e' b w τ γ κ Ψ hω hsmall hS hl _ hH he he' _ hmove hF
  have hsm : c₀ * ω ≤ 1 / 4 := by nlinarith
  have hM := mot_move hc1 hc hc' hW hω hsm hmove
  have hs := split_std m
  have hSl := frame_slab hF hH he
  have hS0 : 0 < S := by linarith
  have hl0 : 0 < lam := by linarith
  have hH0 := hSl.H0
  set φ := phi (incl m) (hor m) (ver m) (eT m) cutoff w τ γ κ with hφ
  have hmv : move w τ γ κ = fun y => y + φ y := rfl
  have hnx : next S lam Ψ (move w τ γ κ) = fun y => S • Ψ (lam⁻¹ • y + φ (lam⁻¹ • y)) := rfl
  have hcω : c₀ * ω ≤ 100 * c₀ ^ 2 * ω := by gcongr; nlinarith
  have h6 : 6 * (c₀ * ω) ≤ 100 * c₀ ^ 2 * ω := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by nlinarith) hω.le
  have hbij : Function.Bijective (move w τ γ κ) := bijective_add (hM.bd.1.differentiable (by simp)) fun y => (hM.bd.one' (by norm_num) y).trans hsm
  refine ⟨fun y => ⟨?_, ?_⟩, hbij, ⟨145, ?_⟩, fun u => ?_⟩
  · rw [hmv, add_sub_cancel_left]; exact (hM.bd.zero' y).trans hcω
  · rw [hmv, hM.fderiv_eq, add_sub_cancel_left]; exact (hM.bd.one' (by norm_num) y).trans hcω
  · have hsc : Function.Bijective fun y : Space (m + 1) => lam⁻¹ • y := (Homeomorph.smulOfNeZero lam⁻¹ (inv_ne_zero hl0.ne')).bijective
    have hsc' : Function.Bijective fun y : Space (m + 1) => S • y := (Homeomorph.smulOfNeZero S hS0.ne').bijective
    have hmet : metric (next S lam Ψ (move w τ γ κ)) = fun u => Kf (fun y => S • Ψ (lam⁻¹ • y + φ (lam⁻¹ • y))) (incl m u) := funext (metric_eq _)
    refine ⟨?_, hsc'.comp (hF.bij.comp (hbij.comp hsc)), fun y => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun u => ?_, fun u => ?_⟩
    · have g1 : ContDiff ℝ 3 fun y : Space (m + 1) => lam⁻¹ • y := contDiff_id.const_smul lam⁻¹
      have g2 : ContDiff ℝ 3 fun y => y + φ y := hM.contDiff.of_le (le_sm 3)
      have g3 : ContDiff ℝ 3 fun y => Ψ (lam⁻¹ • y + φ (lam⁻¹ • y)) := hF.smooth.comp (g2.comp g1)
      exact g3.const_smul S
    · have e1 : fderiv ℝ (next S lam Ψ (move w τ γ κ)) y =
          (S * lam⁻¹) • (fderiv ℝ Ψ (move w τ γ κ (lam⁻¹ • y))).comp (1 + fderiv ℝ φ (lam⁻¹ • y)) := by
        have a := congrFun (fderiv_scale (fun x => Ψ (x + φ x)) S lam⁻¹) y
        have b := congrFun (fderiv_comp_eq (Ψ := Ψ) (Φ := fun y => y + φ y) (hF.smooth.differentiable (by norm_num)) (hM.contDiff.differentiable (by simp))) (lam⁻¹ • y)
        refine a.trans ?_
        rw [b, hM.fderiv_eq]; rfl
      have d1 := hF.inv (move w τ γ κ (lam⁻¹ • y))
      have d2 : (1 + fderiv ℝ φ (lam⁻¹ • y)).det ≠ 0 := det_one_add_ne_zero (((hM.bd.one' (by norm_num) _).trans hsm).trans_lt (by norm_num))
      have e2 : ((S * lam⁻¹) • (fderiv ℝ Ψ (move w τ γ κ (lam⁻¹ • y))).comp (1 + fderiv ℝ φ (lam⁻¹ • y))).det =
          (S * lam⁻¹) ^ Module.finrank ℝ (Space (m + 1)) * ((fderiv ℝ Ψ (move w τ γ κ (lam⁻¹ • y))).det * (1 + fderiv ℝ φ (lam⁻¹ • y)).det) := by
        rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp, ← LinearMap.det_smul]; rfl
      rw [e1, e2]
      exact mul_ne_zero (pow_ne_zero _ (by positivity)) (mul_ne_zero d1 d2)
    · rw [hnx]; exact (next_d2 hM hSl hs hS hl hy).trans (by gcongr)
    · rw [hnx]; exact (next_d3 hM hSl hs hS hl hy).trans (by gcongr)
    · rw [hnx, iteratedFDeriv_two_apply]
      have hb : ∀ z, |ver m z| ≤ 4 → ‖fderiv ℝ (fderiv ℝ Ψ) z (eT m) (eT m)‖ ≤ b := fun z hz => by
        have := hF.dtt z hz; rwa [iteratedFDeriv_two_apply] at this
      have h3 : 3 * (c₀ * ω) * H ≤ 100 * c₀ ^ 2 * ω * H := mul_le_mul_of_nonneg_right (by linarith [hM.small']) hH0
      exact (next_tt hM hSl hs hb hS hl hy).trans (by gcongr)
    · rw [metric_eq, hnx]; exact next_met hM hSl hs hS0 hl u
    · rw [hmet]; exact next_dmet hM hSl he' hs hS0 hl u
  · rw [metric_eq, metric_eq, hnx, delta_eq, map_smul]
    have := next_b hM hSl hs hS0.ne' hl0.ne' u
    rwa [map_smul] at this

/-- The unnamed `e₁` of `StM7` may be replaced by every bound of the metric (from (b)), and all bounds may be increased. -/
theorem Frame.change {Ψ : Space (m + 1) → Space (m + 1)} {H e e' b H₁ e₁ e₁' b₁ : ℝ} (h : Frame Ψ H e e' b) (hH : H ≤ H₁) (he : ∀ u, ‖metric Ψ u - 1‖ ≤ e₁)
    (he' : e' ≤ e₁') (hb : b ≤ b₁) : Frame Ψ H₁ e₁ e₁' b₁ :=
  ⟨h.smooth, h.bij, h.inv, fun y hy => (h.d2 y hy).trans hH, fun y hy => (h.d3 y hy).trans hH, fun y hy => (h.dtt y hy).trans hb, he, fun u => (h.dmet u).trans he'⟩

/-- `Φ - id` has all derivatives up to the third order of size `C ω`, and `Φ` is smooth; `C` depends on nothing but `W`. -/
theorem move_bound (W : ℝ) (hW : 1 ≤ W) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (m : ℕ) (ω : ℝ) (w : Space m → ℝ) (τ γ : Space m → Space m) (κ : Space m → ℝ), 0 < ω → C * ω ≤ 1 →
    MoveBound w τ γ κ W ω → ContDiff ℝ sm (move w τ γ κ) ∧ CkBound 3 (fun y => move w τ γ κ y - y) (C * ω) := by
  obtain ⟨c, hc1, hc, hc'⟩ := exists_cutoff_bound
  have h40 : 40 ≤ 40 * c * W := by nlinarith
  refine ⟨40 * c * W, by linarith, fun m ω w τ γ κ hω hs h => ?_⟩
  obtain ⟨hw, hτ, hγ, hκ⟩ := h
  have hb := phi_ckBound (split_std m) hc hc' hw hτ hγ hκ (by linarith) hω.le (by nlinarith)
  have e : (fun y => move w τ γ κ y - y) = phi (incl m) (hor m) (ver m) (eT m) cutoff w τ γ κ := by funext y; rw [move_eq, add_sub_cancel_left]
  exact ⟨contDiff_id.add hb.1, e ▸ hb⟩

end ThickPoints.Qh
