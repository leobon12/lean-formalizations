import ThickPoints.SkelRT8
import ThickPoints.QeMain

/-!
# M9, tools for one step

Monotonicity of the words, motions of the type `move (θ Y) 0 0 0`, the metric, and M7 with a larger constant.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology Set
open PositiveQMetric
open scoped RealInnerProductSpace

namespace ThickPoints.Qi

open RT8

variable {m : ℕ}

theorem CkBound.mono {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {f : E → F} {B B' : ℝ}
    (h : CkBound k f B) (hB : B ≤ B') : CkBound k f B' :=
  ⟨h.1, fun j hj x => (h.2 j hj x).trans hB⟩

theorem ckBound_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    CkBound k (0 : E → F) B :=
  ⟨contDiff_const, fun j _ x => by
    have : iteratedFDeriv ℝ j (0 : E → F) x = 0 := by
      have := iteratedFDeriv_fun_zero (𝕜 := ℝ) (E := E) (F := F) (n := j)
      exact congrFun this x
    rw [this, norm_zero]; exact hB⟩

theorem MoveBound.mono {w : Space m → ℝ} {τ γ : Space m → Space m} {κ : Space m → ℝ} {W W' ω : ℝ} (h : MoveBound w τ γ κ W ω) (hω : 0 ≤ ω) (hW : W ≤ W') :
    MoveBound w τ γ κ W' ω :=
  ⟨CkBound.mono h.1 (by gcongr), CkBound.mono h.2.1 (by gcongr), CkBound.mono h.2.2.1 (by gcongr), CkBound.mono h.2.2.2 (by gcongr)⟩

/-- The motion of a reveal has size `C_Y θ`. -/
theorem moveBound_quiet {y : Space m → ℝ} {CY θ W : ℝ} (hy : CkBound 4 y CY) (hCY : 0 ≤ CY) (hθ : 0 ≤ θ) (hW : 1 ≤ W) :
    MoveBound (fun u => θ * y u) 0 0 0 W (CY * θ) := by
  have h0 : 0 ≤ W * (CY * θ) ^ 2 := by positivity
  refine ⟨⟨contDiff_const.mul hy.1, fun j hj x => ?_⟩, ckBound_zero 4 h0, ckBound_zero 4 h0, ckBound_zero 4 h0⟩
  have hs : ContDiffAt ℝ j y x := (hy.1.of_le (by unfold sm; exact_mod_cast le_top)).contDiffAt
  have h1 : iteratedFDeriv ℝ j (fun u => θ * y u) x = θ • iteratedFDeriv ℝ j y x := by
    simpa only [smul_eq_mul] using iteratedFDeriv_const_smul_apply' (a := θ) hs
  rw [h1, norm_smul, Real.norm_of_nonneg hθ]
  calc θ * ‖iteratedFDeriv ℝ j y x‖ ≤ θ * CY := by gcongr; exact hy.2 j hj x
    _ = 1 * (CY * θ) := by ring
    _ ≤ W * (CY * θ) := by gcongr

theorem move_zero : move (0 : Space m → ℝ) 0 0 0 = id := by
  funext y
  have h : gradient (0 : Space m → ℝ) (hor m y) = 0 := gradient_fun_const _ _
  simp only [move, Pi.zero_apply, h, add_zero, smul_zero, sub_zero, mul_zero, id, pt, map_zero, zero_smul]

theorem norm_incl (u : Space m) : ‖incl m u‖ = ‖u‖ := (Qe.inclI m).norm_map u

theorem norm_eT : ‖eT m‖ = 1 := by simp [eT]

theorem norm_ver_le : ‖ver m‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    rw [one_mul]; exact PiLp.norm_apply_le y (Fin.last m)

theorem norm_hor_le : ‖hor m‖ ≤ 1 := by
  have h : ContinuousLinearMap.adjoint (incl m) = hor m := Qe.adjoint_incl
  rw [← h, LinearIsometryEquiv.norm_map]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by rw [norm_incl, one_mul]

/-- For a motion with `w` only, `Δ = AᵀA` is at most `4|∇w|²`. -/
theorem norm_delta_quiet_le {w : Space m → ℝ} {h : ℝ} {u : Space m} (hw : ‖gradient w u‖ ≤ h) : ‖delta w 0 0 0 u‖ ≤ 4 * h ^ 2 := by
  have h0 : 0 ≤ h := (norm_nonneg _).trans hw
  set A : Space (m + 1) →L[ℝ] Space (m + 1) :=
    ((innerSL ℝ (gradient w u)).comp (hor m)).smulRight (eT m) - (ver m).smulRight (incl m (gradient w u)) with hA
  have hf : fderiv ℝ (0 : Space m → Space m) u = 0 := fderiv_const_apply _
  have hd : delta w 0 0 0 u = (ContinuousLinearMap.adjoint A).comp A := by
    have hB : (incl m).comp ((fderiv ℝ (0 : Space m → Space m) u).comp (hor m)) - (ver m).smulRight (incl m ((0 : Space m → Space m) u)) +
        (0 : Space m → ℝ) u • (ver m).smulRight (eT m) = 0 := by
      rw [hf]; ext x; simp
    rw [delta]; simp only [hB, map_zero, add_zero, zero_add, hA]
  have hA2 : ‖A‖ ≤ 2 * h := by
    have h1 : ‖((innerSL ℝ (gradient w u)).comp (hor m)).smulRight (eT m)‖ ≤ h := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_eT, mul_one]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [innerSL_apply_norm]
      calc _ ≤ h * 1 := by gcongr; exact norm_hor_le
        _ = h := mul_one h
    have h2 : ‖(ver m).smulRight (incl m (gradient w u))‖ ≤ h := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_incl]
      calc _ ≤ 1 * h := by gcongr; exact norm_ver_le
        _ = h := one_mul h
    exact (norm_sub_le _ _).trans (by linarith)
  rw [hd]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  nlinarith [norm_nonneg A]

theorem norm_gradient_le {w : Space m → ℝ} {B : ℝ} (h : CkBound 4 w B) (u : Space m) : ‖gradient w u‖ ≤ B := by
  have h1 := h.2 1 (by norm_num) u
  rw [norm_iteratedFDeriv_one] at h1
  rwa [gradient, LinearIsometryEquiv.norm_map]

theorem adjoint_metric (Ψ : Space (m + 1) → Space (m + 1)) (u : Space m) : ContinuousLinearMap.adjoint (metric Ψ u) = metric Ψ u := by
  rw [metric, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

theorem contDiff_metric {Ψ : Space (m + 1) → Space (m + 1)} (h : ContDiff ℝ 3 Ψ) : ContDiff ℝ 1 (metric Ψ) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ Ψ) := h.fderiv_right (by norm_num)
  have h2 : ContDiff ℝ 1 fun u : Space m => fderiv ℝ Ψ (pt u 0) := by
    refine h1.comp ?_
    unfold pt
    exact (incl m).contDiff.add contDiff_const
  exact ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Space (m + 1)) (F := Space (m + 1))).toContinuousLinearEquiv.contDiff.restrict_scalars ℝ |>.comp h2).clm_comp h2

theorem Frame.mono {Ψ : Space (m + 1) → Space (m + 1)} {H H' e e₁ e' e₁' b b' : ℝ} (h : Frame Ψ H e e' b) (hH : H ≤ H') (he : ∀ u, ‖metric Ψ u - 1‖ ≤ e₁)
    (he' : e' ≤ e₁') (hb : b ≤ b') : Frame Ψ H' e₁ e₁' b' :=
  ⟨h.smooth, h.bij, h.inv, fun y hy => (h.d2 y hy).trans hH, fun y hy => (h.d3 y hy).trans hH, fun y hy => (h.dtt y hy).trans hb, he, fun u => (h.dmet u).trans he'⟩

theorem metric_id (u : Space m) : metric (id : Space (m + 1) → Space (m + 1)) u = 1 := by
  rw [metric, fderiv_id]
  ext1 x
  exact ext_inner_right ℝ fun y => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]; rfl

theorem frame_id {H e e' b : ℝ} (hH : 0 ≤ H) (he : 0 ≤ e) (he' : 0 ≤ e') (hb : 0 ≤ b) : Frame (id : Space (m + 1) → Space (m + 1)) H e e' b := by
  have h1 : fderiv ℝ (id : Space (m + 1) → Space (m + 1)) = fun _ => ContinuousLinearMap.id ℝ _ := by funext y; exact fderiv_id
  have h2 : ∀ (j : ℕ) y, iteratedFDeriv ℝ (j + 2) (id : Space (m + 1) → Space (m + 1)) y = 0 := fun j y => by
    rw [← norm_eq_zero, ← norm_iteratedFDeriv_fderiv, h1, iteratedFDeriv_succ_const]; simp
  have h3 : metric (id : Space (m + 1) → Space (m + 1)) = fun _ => 1 := funext metric_id
  refine ⟨contDiff_id, Function.bijective_id, fun y => ?_, fun y _ => ?_, fun y _ => ?_, fun y _ => ?_, fun u => ?_, fun u => ?_⟩
  · rw [h1]; simp [ContinuousLinearMap.det]
  · rw [h2 0, norm_zero]; exact hH
  · rw [h2 1, norm_zero]; exact hH
  · rw [h2 0]; simpa using hb
  · rw [metric_id, sub_self, norm_zero]; exact he
  · rw [h3, fderiv_const_apply]; exact (norm_zero (E := Space m →L[ℝ] Space (m + 1) →L[ℝ] Space (m + 1))).le.trans he'

/-- M7 with every larger constant, only the parts which are needed here. -/
theorem step_of_M7 (h : StM7) (hm : 1 ≤ m) {W : ℝ} (hW : 1 ≤ W) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C, C₀ ≤ C →
    ∀ (ω S lam H e e' b : ℝ) (w : Space m → ℝ) (τ γ : Space m → Space m) (κ : Space m → ℝ) (Ψ : Space (m + 1) → Space (m + 1)),
    0 < ω → C * ω ≤ 1 → 8 ≤ S → S ≤ lam → lam ≤ 2 * S → H ≤ 1 → e ≤ 1 → e' ≤ 1 → b ≤ 1 → MoveBound w τ γ κ W ω → Frame Ψ H e e' b →
      (∃ e₁, Frame (next S lam Ψ (move w τ γ κ)) ((4 * H + C * ω) / S) e₁ ((2 * e' + C * (ω * H + ω ^ 2 + ω * e)) / S) ((b + C * ω * H) / S)) ∧
      ∀ u, ‖(lam / S) ^ 2 • metric (next S lam Ψ (move w τ γ κ)) (lam • u) - metric Ψ u - delta w τ γ κ u‖ ≤ C * (ω * H + ω * e + ω ^ 2 * e' + ω ^ 3) := by
  obtain ⟨C₀, hC₀, hs⟩ := h m W hm hW
  refine ⟨C₀, hC₀, fun C hC ω S lam H e e' b w τ γ κ Ψ hω hCω hS hl hl2 hH he he' hb hM hF => ?_⟩
  have H0 : 0 ≤ H := (norm_nonneg _).trans (hF.d2 0 (by simp))
  have e0 : 0 ≤ e := (norm_nonneg _).trans (hF.met 0)
  have e0' : 0 ≤ e' := (norm_nonneg (fderiv ℝ (metric Ψ) 0)).trans (hF.dmet 0)
  obtain ⟨-, -, ⟨e₁, hF₁⟩, hG⟩ := hs ω S lam H e e' b w τ γ κ Ψ hω ((by gcongr : C₀ * ω ≤ C * ω).trans hCω) hS hl hl2 hH he he' hb hM hF
  have hS0 : 0 < S := by linarith
  refine ⟨⟨e₁, Frame.mono hF₁ (by gcongr) hF₁.met (by gcongr) (by gcongr)⟩, fun u => (hG u).trans (by gcongr)⟩

/-- The new metric from `β 𝒢⁺ ≈ 𝒢 + Δ`. -/
theorem norm_new_metric_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T G D : E →L[ℝ] E} {β c c' x y z : ℝ} (hβ : 1 ≤ β)
    (h1 : ‖β • T - G - D‖ ≤ x) (h2 : ‖G + D - c • (1 : E →L[ℝ] E)‖ ≤ y) (h3 : |c - β * c'| ≤ z) : ‖T - c' • (1 : E →L[ℝ] E)‖ ≤ x + y + z := by
  have e : β • (T - c' • (1 : E →L[ℝ] E)) = (β • T - G - D) + (G + D - c • (1 : E →L[ℝ] E)) + (c - β * c') • (1 : E →L[ℝ] E) := by
    module
  have h4 : ‖(c - β * c') • (1 : E →L[ℝ] E)‖ ≤ z := by
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ |c - β * c'| * 1 := by gcongr; exact ContinuousLinearMap.norm_id_le
      _ ≤ z := by rwa [mul_one]
  have h5 : β * ‖T - c' • (1 : E →L[ℝ] E)‖ ≤ x + y + z := by
    rw [← Real.norm_of_nonneg (zero_le_one.trans hβ), ← norm_smul, e]
    exact (norm_add₃_le).trans (by linarith)
  exact (le_mul_of_one_le_left (norm_nonneg _) hβ).trans h5

end ThickPoints.Qi
