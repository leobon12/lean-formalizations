import ThickPoints.QhSplit
import ThickPoints.QhChain

/-! # M7, part 5: the metric `DΨᵀ DΨ` in the slab `|t| ≤ 4` and along a displaced surface -/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
open Set

namespace ThickPoints.Qh

universe u
variable {U E : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {i : U →L[ℝ] E} {q : E →L[ℝ] U} {t : E →L[ℝ] ℝ} {n : E}

/-- `y ↦ DΨ(y)ᵀ DΨ(y)`. -/
def Kf (Ψ : E → E) (y : E) : E →L[ℝ] E := tr E (fderiv ℝ Ψ y) (fderiv ℝ Ψ y)

theorem convex_slab (t : E →L[ℝ] ℝ) : Convex ℝ {y | |t y| ≤ 4} := by
  have : {y | |t y| ≤ 4} = (t : E →ₗ[ℝ] ℝ) ⁻¹' Icc (-4) 4 := by ext y; simp [abs_le]
  rw [this]; exact (convex_Icc _ _).linear_preimage _

/-- A function whose derivative is at most `B` in the slab. -/
theorem slab_lip {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G} (hf : Differentiable ℝ f) {B : ℝ}
    (hB : ∀ y, |t y| ≤ 4 → ‖fderiv ℝ f y‖ ≤ B) {x y : E} (hx : |t x| ≤ 4) (hy : |t y| ≤ 4) : ‖f y - f x‖ ≤ B * ‖y - x‖ :=
  (convex_slab t).norm_image_sub_le_of_norm_fderiv_le (fun z _ => hf z) (fun z hz => hB z hz) hx hy

structure Slab (i : U →L[ℝ] E) (t : E →L[ℝ] ℝ) (Ψ : E → E) (H e e' : ℝ) : Prop where
  smooth : ContDiff ℝ 3 Ψ
  d2 : ∀ y, |t y| ≤ 4 → ‖iteratedFDeriv ℝ 2 Ψ y‖ ≤ H
  d3 : ∀ y, |t y| ≤ 4 → ‖iteratedFDeriv ℝ 3 Ψ y‖ ≤ H
  met : ∀ u, ‖Kf Ψ (i u) - 1‖ ≤ e
  dmet : ∀ u, ‖fderiv ℝ (fun u => Kf Ψ (i u)) u‖ ≤ e'
  H1 : H ≤ 1
  e1 : e ≤ 1

variable {Ψ : E → E} {H e e' : ℝ}

theorem Slab.H0 (h : Slab i t Ψ H e e') : 0 ≤ H := (norm_nonneg _).trans (h.d2 0 (by simp))

theorem Slab.d1 (h : Slab i t Ψ H e e') (hs : Split i q t n) {y : E} (hy : |t y| ≤ 4) : ‖fderiv ℝ Ψ y‖ ≤ 6 := by
  have h1 : ContDiff ℝ 2 (fderiv ℝ Ψ) := h.smooth.fderiv_right (by norm_num)
  have a : ‖fderiv ℝ Ψ (i (q y))‖ ≤ 2 := by
    have e1 : ‖Kf Ψ (i (q y))‖ = ‖fderiv ℝ Ψ (i (q y))‖ * ‖fderiv ℝ Ψ (i (q y))‖ := ContinuousLinearMap.norm_adjoint_comp_self _
    have e2 : ‖Kf Ψ (i (q y))‖ ≤ 2 := by
      have e3 : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      calc ‖Kf Ψ (i (q y))‖ = ‖(Kf Ψ (i (q y)) - 1) + 1‖ := by rw [sub_add_cancel]
        _ ≤ 1 + 1 := (norm_add_le _ _).trans (add_le_add ((h.met _).trans h.e1) e3)
        _ = 2 := by norm_num
    nlinarith [norm_nonneg (fderiv ℝ Ψ (i (q y)))]
  have b := slab_lip (t := t) (f := fderiv ℝ Ψ) (h1.differentiable (by norm_num)) (B := H)
    (fun z hz => by rw [← norm_iteratedFDeriv_two]; exact h.d2 z hz) (x := i (q y)) (y := y) (by rw [hs.t_i]; simp) hy
  have c : ‖y - i (q y)‖ ≤ 4 := by
    have : y - i (q y) = t y • n := by rw [sub_eq_iff_eq_add', hs.dec]
    rw [this, norm_smul, Real.norm_eq_abs]
    nlinarith [hs.norm_n, norm_nonneg n, abs_nonneg (t y)]
  calc ‖fderiv ℝ Ψ y‖ = ‖fderiv ℝ Ψ (i (q y)) + (fderiv ℝ Ψ y - fderiv ℝ Ψ (i (q y)))‖ := by congr 1; abel
    _ ≤ 2 + H * ‖y - i (q y)‖ := (norm_add_le _ _).trans (add_le_add a b)
    _ ≤ 2 + 1 * 4 := by have := h.H0; have := h.H1; gcongr
    _ = 6 := by norm_num

theorem Kf_contDiff (hΨ : ContDiff ℝ 3 Ψ) : ContDiff ℝ 2 (Kf Ψ) := by
  have h1 : ContDiff ℝ 2 (fderiv ℝ Ψ) := hΨ.fderiv_right (by norm_num)
  exact ((tr E).contDiff.comp h1).clm_apply h1

theorem Slab.dK (h : Slab i t Ψ H e e') (hs : Split i q t n) {y : E} (hy : |t y| ≤ 4) : ‖fderiv ℝ (Kf Ψ) y‖ ≤ 12 * H := by
  have h1 : ContDiff ℝ 2 (fderiv ℝ Ψ) := h.smooth.fderiv_right (by norm_num)
  have hd := (h1.differentiable (by norm_num)) y
  have a := norm_fderiv_bil_le (tr E) norm_tr_le hd hd
  have b := h.d2 y hy
  rw [norm_iteratedFDeriv_two] at b
  have c := h.d1 hs hy
  have := h.H0
  refine a.trans ?_
  have p := mul_le_mul b c (norm_nonneg _) this
  have p' := mul_le_mul c b (norm_nonneg _) (by norm_num)
  linarith

theorem Slab.ddK (h : Slab i t Ψ H e e') (hs : Split i q t n) {y : E} (hy : |t y| ≤ 4) : ‖fderiv ℝ (fderiv ℝ (Kf Ψ)) y‖ ≤ 14 * H := by
  have h1 : ContDiff ℝ 2 (fderiv ℝ Ψ) := h.smooth.fderiv_right (by norm_num)
  have a := (tr E).norm_iteratedFDeriv_le_of_bilinear_of_le_one h1 h1 y (n := 2) (by norm_num) norm_tr_le
  have e3 : ‖iteratedFDeriv ℝ (2 - 2) (fderiv ℝ Ψ) y‖ = ‖fderiv ℝ Ψ y‖ := norm_iteratedFDeriv_zero
  have e2 : ‖iteratedFDeriv ℝ 2 (fderiv ℝ Ψ) y‖ = ‖iteratedFDeriv ℝ 3 Ψ y‖ := norm_iteratedFDeriv_fderiv
  have e1 : ‖iteratedFDeriv ℝ 1 (fderiv ℝ Ψ) y‖ = ‖iteratedFDeriv ℝ 2 Ψ y‖ := norm_iteratedFDeriv_fderiv
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, e3] at a
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right, norm_iteratedFDeriv_zero, Nat.sub_zero, show 2 - 1 = 1 from rfl, e1, e2,
    Nat.cast_one, one_mul, Nat.cast_ofNat] at a
  rw [← norm_iteratedFDeriv_two]
  refine a.trans ?_
  have b2 := h.d2 y hy
  have b3 := h.d3 y hy
  have c := h.d1 hs hy
  have := h.H0
  have p := mul_le_mul b3 c (norm_nonneg _) this
  have p' := mul_le_mul c b3 (norm_nonneg _) (by norm_num)
  have p2 := mul_le_mul b2 (b2.trans h.H1) (norm_nonneg _) this
  linarith

/-- The metric along the displaced surface `u ↦ (u + τ(u), w(u))`. -/
theorem Slab.along (h : Slab i t Ψ H e e') (hs : Split i q t n) {w : U → ℝ} {τ : U → U} {a b : ℝ} (hw : Differentiable ℝ w) (hτ : Differentiable ℝ τ)
    (hw0 : ∀ u, |w u| ≤ a) (hw1 : ∀ u, ‖fderiv ℝ w u‖ ≤ a) (hτ0 : ∀ u, ‖τ u‖ ≤ b) (hτ1 : ∀ u, ‖fderiv ℝ τ u‖ ≤ b) (ha : a ≤ 1) (hb : b ≤ 1) (u : U) :
    ‖Kf Ψ (i (u + τ u) + w u • n) - Kf Ψ (i u)‖ ≤ 12 * H * a + e' * b ∧
      ‖fderiv ℝ (fun u => Kf Ψ (i (u + τ u) + w u • n)) u‖ ≤ (1 + b) * e' + 40 * a * H := by
  have hK := Kf_contDiff h.smooth
  have hKd : Differentiable ℝ (Kf Ψ) := hK.differentiable (by norm_num)
  have hK' : Differentiable ℝ (fderiv ℝ (Kf Ψ)) := (hK.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hH := h.H0
  have ha0 : 0 ≤ a := (abs_nonneg _).trans (hw0 u)
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hτ0 u)
  have he0 : 0 ≤ e' := (norm_nonneg _).trans (h.dmet u)
  have tz : t (i (u + τ u) + w u • n) = w u := by simp [hs.t_i, hs.t_n, -map_add, map_add t]
  have hz : |t (i (u + τ u) + w u • n)| ≤ 4 := by rw [tz]; linarith [hw0 u]
  have hz0 : |t (i (u + τ u))| ≤ 4 := by rw [hs.t_i]; simp
  have hn : ‖(i (u + τ u) + w u • n) - i (u + τ u)‖ ≤ a := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    calc |w u| * ‖n‖ ≤ a * 1 := mul_le_mul (hw0 u) hs.norm_n (norm_nonneg _) ha0
      _ = a := mul_one a
  have hgd : Differentiable ℝ fun u => Kf Ψ (i u) := hKd.comp i.differentiable
  constructor
  · have p1 := slab_lip (t := t) hKd (fun y hy => h.dK hs hy) hz0 hz
    have p2 : ‖Kf Ψ (i (u + τ u)) - Kf Ψ (i u)‖ ≤ e' * ‖(u + τ u) - u‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun u => Kf Ψ (i u)) (fun z _ => hgd z) (fun z _ => h.dmet z) (mem_univ u) (mem_univ (u + τ u))
    rw [add_sub_cancel_left] at p2
    calc ‖Kf Ψ (i (u + τ u) + w u • n) - Kf Ψ (i u)‖
        = ‖(Kf Ψ (i (u + τ u) + w u • n) - Kf Ψ (i (u + τ u))) + (Kf Ψ (i (u + τ u)) - Kf Ψ (i u))‖ := by congr 1; abel
      _ ≤ 12 * H * a + e' * b := (norm_add_le _ _).trans (add_le_add (p1.trans (by gcongr)) (p2.trans (by gcongr; exact hτ0 u)))
  · have dz : HasFDerivAt (fun u => i (u + τ u) + w u • n) (i.comp (ContinuousLinearMap.id ℝ U + fderiv ℝ τ u) + (fderiv ℝ w u).smulRight n) u :=
      (i.hasFDerivAt.comp u ((hasFDerivAt_id u).add (hτ u).hasFDerivAt)).add ((hw u).hasFDerivAt.smul_const n)
    have dc : HasFDerivAt (fun u => Kf Ψ (i (u + τ u) + w u • n)) ((fderiv ℝ (Kf Ψ) (i (u + τ u) + w u • n)).comp
        (i.comp (ContinuousLinearMap.id ℝ U + fderiv ℝ τ u) + (fderiv ℝ w u).smulRight n)) u :=
      HasFDerivAt.comp (g := Kf Ψ) (f := fun u => i (u + τ u) + w u • n) u (hKd (i (u + τ u) + w u • n)).hasFDerivAt dz
    rw [dc.fderiv]
    set T := fderiv ℝ (Kf Ψ) (i (u + τ u) + w u • n) with hT
    set T0 := fderiv ℝ (Kf Ψ) (i (u + τ u)) with hT0
    have q1 : ‖T - T0‖ ≤ 14 * H * a := (slab_lip (t := t) hK' (fun y hy => h.ddK hs hy) hz0 hz).trans (by gcongr)
    have q2 : ‖T0.comp i‖ ≤ e' := by
      have : HasFDerivAt (fun u => Kf Ψ (i u)) (T0.comp i) (u + τ u) := HasFDerivAt.comp (g := Kf Ψ) (f := fun u => i u) _ (hKd _).hasFDerivAt i.hasFDerivAt
      rw [← this.fderiv]; exact h.dmet _
    have q3 : ‖T‖ ≤ 12 * H := h.dK hs hz
    have q4 : ‖T.comp i‖ ≤ e' + 14 * H * a := by
      have : T.comp i = T0.comp i + (T - T0).comp i := by ext v; simp
      rw [this]
      refine (norm_add_le _ _).trans (add_le_add q2 ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_))
      calc ‖T - T0‖ * ‖i‖ ≤ 14 * H * a * 1 := mul_le_mul q1 hs.norm_i (norm_nonneg _) (by positivity)
        _ = _ := mul_one _
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have e1 : (T.comp (i.comp (ContinuousLinearMap.id ℝ U + fderiv ℝ τ u) + (fderiv ℝ w u).smulRight n)) v =
        (T.comp i) (v + fderiv ℝ τ u v) + fderiv ℝ w u v • T n := by simp
    rw [e1]
    have r1 : ‖v + fderiv ℝ τ u v‖ ≤ (1 + b) * ‖v‖ := by
      have := (fderiv ℝ τ u).le_of_opNorm_le (hτ1 u) v
      linarith [norm_add_le v (fderiv ℝ τ u v)]
    have r2 : ‖(T.comp i) (v + fderiv ℝ τ u v)‖ ≤ (e' + 14 * H * a) * ((1 + b) * ‖v‖) := (ContinuousLinearMap.le_of_opNorm_le _ q4 _).trans (by gcongr)
    have r3 : ‖fderiv ℝ w u v • T n‖ ≤ (a * ‖v‖) * (12 * H) := by
      rw [norm_smul]
      refine mul_le_mul ((fderiv ℝ w u).le_of_opNorm_le (hw1 u) v) ?_ (norm_nonneg _) (by positivity)
      calc ‖T n‖ ≤ 12 * H * ‖n‖ := T.le_of_opNorm_le q3 n
        _ ≤ 12 * H * 1 := by gcongr; exact hs.norm_n
        _ = _ := mul_one _
    refine (norm_add_le _ _).trans ((add_le_add r2 r3).trans ?_)
    have s1 : 14 * H * a * b ≤ 14 * H * a * 1 := by gcongr
    have hv := norm_nonneg v
    have : (e' + 14 * H * a) * (1 + b) + a * (12 * H) ≤ (1 + b) * e' + 40 * a * H := by nlinarith [mul_nonneg hH ha0]
    calc (e' + 14 * H * a) * ((1 + b) * ‖v‖) + a * ‖v‖ * (12 * H) = ((e' + 14 * H * a) * (1 + b) + a * (12 * H)) * ‖v‖ := by ring
      _ ≤ _ := by gcongr

end ThickPoints.Qh
