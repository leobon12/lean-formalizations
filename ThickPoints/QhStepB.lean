import ThickPoints.QhStepA

/-! # M7, part 7: the metric of the next frame, (b), and its derivative -/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open Set

namespace ThickPoints.Qh

universe u
variable {U E : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {i : U →L[ℝ] E} {q : E →L[ℝ] U} {t : E →L[ℝ] ℝ} {n : E}
variable {φ : E → E} {w : U → ℝ} {τ : U → U} {A B : U → E →L[ℝ] E} {c₀ ω : ℝ} {Ψ : E → E} {H e e' : ℝ}

local notation "adj" => ContinuousLinearMap.adjoint

/-- `DΦᵀ (DΨᵀDΨ)(Φ(u,0)) DΦ` at `(u,0)`. -/
def Mf (i : U →L[ℝ] E) (n : E) (w : U → ℝ) (τ : U → U) (A B : U → E →L[ℝ] E) (Ψ : E → E) (u : U) : E →L[ℝ] E :=
  (adj (1 + (A u + B u))).comp ((Kf Ψ (i (u + τ u) + w u • n)).comp (1 + (A u + B u)))

theorem next_metric (h : Mot i t n φ w τ A B c₀ ω) (hΨ : Slab i t Ψ H e e') (S l : ℝ) (v : U) :
    Kf (fun y => S • Ψ (l⁻¹ • y + φ (l⁻¹ • y))) (i v) = (S * l⁻¹) ^ 2 • Mf i n w τ A B Ψ (l⁻¹ • v) := by
  have e1 : fderiv ℝ (fun y => S • Ψ (l⁻¹ • y + φ (l⁻¹ • y))) (i v) =
      (S * l⁻¹) • (fderiv ℝ Ψ (i (l⁻¹ • v + τ (l⁻¹ • v)) + w (l⁻¹ • v) • n)).comp (1 + (A (l⁻¹ • v) + B (l⁻¹ • v))) := by
    have a := congrFun (fderiv_scale (fun x => Ψ (x + φ x)) S l⁻¹) (i v)
    have b := congrFun (fderiv_comp_eq (Ψ := Ψ) (Φ := fun y => y + φ y) (hΨ.smooth.differentiable (by norm_num)) (h.contDiff.differentiable (by simp))) (l⁻¹ • i v)
    have c : l⁻¹ • i v + φ (l⁻¹ • i v) = i (l⁻¹ • v + τ (l⁻¹ • v)) + w (l⁻¹ • v) • n := by rw [← map_smul, h.val, map_add]; abel
    refine a.trans ?_
    rw [b, h.fderiv_eq]
    simp only [c, ContinuousLinearMap.compL_apply]
    rw [← map_smul, h.dz]
  rw [Kf, e1, Mf, Kf]
  simp only [map_smul, smul_apply, tr_apply, ContinuousLinearMap.adjoint_comp, smul_smul, ContinuousLinearMap.comp_assoc, pow_two]

theorem Mot.ω1 (h : Mot i t n φ w τ A B c₀ ω) : ω ≤ 1 / 4 := by nlinarith [h.c1, h.ω0, h.small]

theorem Mot.sq_le (h : Mot i t n φ w τ A B c₀ ω) : c₀ * ω ^ 2 ≤ c₀ * ω := by nlinarith [h.c1, h.ω0, h.ω1, h.small', mul_nonneg h.small' (sub_nonneg.2 (h.ω1.trans (by norm_num : (1 : ℝ) / 4 ≤ 1)))]

theorem Mot.along (h : Mot i t n φ w τ A B c₀ ω) (hΨ : Slab i t Ψ H e e') (hs : Split i q t n) (u : U) :
    ‖Kf Ψ (i (u + τ u) + w u • n) - Kf Ψ (i u)‖ ≤ 12 * H * (c₀ * ω) + e' * (c₀ * ω ^ 2) ∧
      ‖fderiv ℝ (fun u => Kf Ψ (i (u + τ u) + w u • n)) u‖ ≤ (1 + c₀ * ω ^ 2) * e' + 40 * (c₀ * ω) * H :=
  hΨ.along hs (h.wbd.1.differentiable (by simp)) (h.τbd.1.differentiable (by simp)) (fun u => h.wbd.zero' u) (fun u => h.wbd.one' le_rfl u)
    (fun u => h.τbd.zero' u) (fun u => h.τbd.one' le_rfl u) (h.small.trans (by norm_num)) (h.sq_le.trans (h.small.trans (by norm_num))) u

theorem Mot.Yn (h : Mot i t n φ w τ A B c₀ ω) (u : U) : ‖A u + B u‖ ≤ c₀ * ω := by rw [← h.dz]; exact h.bd.one' (by norm_num) _

/-- **(b)**, with explicit constants. -/
theorem next_b (h : Mot i t n φ w τ A B c₀ ω) (hΨ : Slab i t Ψ H e e') (hs : Split i q t n) {S l : ℝ} (hS : S ≠ 0) (hl : l ≠ 0) (u : U) :
    ‖(l / S) ^ 2 • Kf (fun y => S • Ψ (l⁻¹ • y + φ (l⁻¹ • y))) (i (l • u)) - Kf Ψ (i u) - (B u + adj (B u) + (adj (A u)).comp (A u))‖ ≤
      100 * c₀ ^ 2 * (ω * H + ω * e + ω ^ 2 * e' + ω ^ 3) := by
  have e1 : (l / S) ^ 2 • Kf (fun y => S • Ψ (l⁻¹ • y + φ (l⁻¹ • y))) (i (l • u)) = Mf i n w τ A B Ψ u := by
    rw [next_metric h hΨ, smul_smul, smul_smul, inv_mul_cancel₀ hl, one_smul]
    have : (l / S) ^ 2 * (S * l⁻¹) ^ 2 = 1 := by field_simp
    rw [this, one_smul]
  rw [e1]
  have hB : ‖B u‖ ≤ c₀ * ω ^ 2 := h.Bbd.zero' u
  have hA : ‖A u‖ ≤ 2 * (c₀ * ω) := by
    have : A u = (A u + B u) - B u := by abel
    rw [this]; exact (norm_sub_le _ _).trans (by linarith [h.Yn u, h.sq_le])
  have he' : 0 ≤ e' := (norm_nonneg _).trans (hΨ.dmet u)
  have he : 0 ≤ e := (norm_nonneg _).trans (hΨ.met u)
  have hH := hΨ.H0
  have key := metric_algebra (A u) (B u) (Kf Ψ (i (u + τ u) + w u • n)) (Kf Ψ (i u)) (h.anti u) hA hB (h.Yn u) (h.small.trans (by norm_num)) (h.along hΨ hs u).1 (hΨ.met u)
  refine key.trans ?_
  have hc := h.c1
  have hsm := h.small
  have hω := h.ω0
  have hω1 := h.ω1
  have hcc : c₀ ≤ c₀ ^ 2 := by nlinarith
  set p := 12 * H * (c₀ * ω) + e' * (c₀ * ω ^ 2) with hp
  have hp0 : 0 ≤ p := by positivity
  have a1 : c₀ * ω * p ≤ 1 / 4 * p := mul_le_mul_of_nonneg_right hsm hp0
  have a2 : (c₀ * ω ^ 2) ^ 2 ≤ c₀ ^ 2 * ω ^ 3 := by
    have : c₀ ^ 2 * ω ^ 3 * ω ≤ c₀ ^ 2 * ω ^ 3 * 1 := by gcongr; linarith
    nlinarith
  have b1 : c₀ * (ω * H) ≤ c₀ ^ 2 * (ω * H) := by gcongr
  have b2 : c₀ * (ω * e) ≤ c₀ ^ 2 * (ω * e) := by gcongr
  have b3 : c₀ * (ω ^ 2 * e') ≤ c₀ ^ 2 * (ω ^ 2 * e') := by gcongr
  have p1 : 0 ≤ c₀ ^ 2 * (ω * H) := by positivity
  have p2 : 0 ≤ c₀ ^ 2 * (ω * e) := by positivity
  have p3 : 0 ≤ c₀ ^ 2 * (ω ^ 2 * e') := by positivity
  have p4 : 0 ≤ c₀ ^ 2 * ω ^ 3 := by positivity
  have e2 : 2 * (2 * (c₀ * ω)) * (c₀ * ω ^ 2) = 4 * (c₀ ^ 2 * ω ^ 3) := by ring
  have e3 : 3 * (c₀ * ω) * (e + p) + p = 3 * (c₀ * (ω * e)) + 3 * (c₀ * ω * p) + p := by ring
  have e4 : p = 12 * (c₀ * (ω * H)) + c₀ * (ω ^ 2 * e') := by rw [hp]; ring
  rw [add_assoc, e2, e3]
  linarith

theorem smooth_Q (h : Mot i t n φ w τ A B c₀ ω) (hΨ : Slab i t Ψ H e e') : Differentiable ℝ fun u => Kf Ψ (i (u + τ u) + w u • n) := by
  have h1 : Differentiable ℝ fun u => i (u + τ u) + w u • n :=
    (i.differentiable.comp (differentiable_id.add (h.τbd.1.differentiable (by simp)))).add ((h.wbd.1.differentiable (by simp)).smul_const n)
  exact ((Kf_contDiff hΨ.smooth).differentiable (by norm_num)).comp h1

theorem smooth_Y (h : Mot i t n φ w τ A B c₀ ω) (hs : Split i q t n) :
    Differentiable ℝ (fun u => A u + B u) ∧ ∀ u, ‖fderiv ℝ (fun u => A u + B u) u‖ ≤ c₀ * ω := by
  have e1 : (fun u => A u + B u) = fun u => fderiv ℝ φ (i u) := funext fun u => (h.dz u).symm
  have h1 : Differentiable ℝ (fderiv ℝ φ) := (h.bd.1.fderiv_right (m := sm) (by simp)).differentiable (by simp)
  rw [e1]
  refine ⟨h1.comp i.differentiable, fun u => (norm_fderiv_comp_le' (h1 _) i.differentiableAt).trans ?_⟩
  rw [i.fderiv]
  have h2 : ‖fderiv ℝ (fderiv ℝ φ) (i u)‖ ≤ c₀ * ω := by rw [← norm_iteratedFDeriv_two]; exact h.bd.2 2 (by norm_num) _
  exact (mul_le_mul h2 hs.norm_i (norm_nonneg _) h.small').trans (mul_one _).le

/-- The derivative of `DΦᵀ 𝒢̂ DΦ`: no first-order term. -/
theorem norm_dM_le (h : Mot i t n φ w τ A B c₀ ω) (hΨ : Slab i t Ψ H e e') (he1 : e' ≤ 1) (hs : Split i q t n) (u : U) :
    ‖fderiv ℝ (Mf i n w τ A B Ψ) u‖ ≤ 2 * e' + 100 * c₀ ^ 2 * (ω * H + ω ^ 2 + ω * e) := by
  have hQd := smooth_Q h hΨ
  obtain ⟨hYd, hYn⟩ := smooth_Y h hs
  have hBd : Differentiable ℝ B := h.Bbd.1.differentiable (by simp)
  have he' : 0 ≤ e' := (norm_nonneg _).trans (hΨ.dmet u)
  have he : 0 ≤ e := (norm_nonneg _).trans (hΨ.met u)
  have hH := hΨ.H0
  have n1 : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have al := h.along hΨ hs u
  set Y := fun u => A u + B u with hY
  set Q := fun u => Kf Ψ (i (u + τ u) + w u • n) - 1 with hQ
  have hQd' : Differentiable ℝ Q := hQd.sub_const 1
  have dQ : ‖fderiv ℝ Q u‖ ≤ (1 + c₀ * ω ^ 2) * e' + 40 * (c₀ * ω) * H := by
    have : fderiv ℝ Q u = fderiv ℝ (fun u => Kf Ψ (i (u + τ u) + w u • n)) u := fderiv_sub_const 1
    rw [this]; exact al.2
  have nQ : ‖Q u‖ ≤ e + (12 * H * (c₀ * ω) + e' * (c₀ * ω ^ 2)) := by
    have : Q u = (Kf Ψ (i u) - 1) + (Kf Ψ (i (u + τ u) + w u • n) - Kf Ψ (i u)) := by simp only [hQ]; abel
    rw [this]; exact (norm_add_le _ _).trans (add_le_add (hΨ.met u) al.1)
  have nY : ‖Y u‖ ≤ c₀ * ω := h.Yn u
  have hexp : Mf i n w τ A B Ψ = fun u => 1 + (B u + tr E (B u) 1) + tr E (Y u) (Y u) + Q u + tr E (Y u) (Q u) +
      ContinuousLinearMap.compL ℝ E E E (Q u) (Y u) + tr E (Y u) (ContinuousLinearMap.compL ℝ E E E (Q u) (Y u)) := by
    funext u
    rw [Mf, metric_expand _ _ _ (h.anti u)]
    have : (adj (B u)).comp (1 : E →L[ℝ] E) = adj (B u) := ContinuousLinearMap.comp_id _
    simp only [tr_apply, this, ContinuousLinearMap.compL_apply, hY, hQ]
  have b1 : ∀ {f g : U → E →L[ℝ] E}, Differentiable ℝ f → Differentiable ℝ g → Differentiable ℝ fun u => tr E (f u) (g u) := fun hf hg =>
    fun u => ((tr E).hasFDerivAt_of_bilinear (hf u).hasFDerivAt (hg u).hasFDerivAt).differentiableAt
  have d5 : Differentiable ℝ fun u => ContinuousLinearMap.compL ℝ E E E (Q u) (Y u) := fun u =>
    ((ContinuousLinearMap.compL ℝ E E E).hasFDerivAt_of_bilinear (hQd' u).hasFDerivAt (hYd u).hasFDerivAt).differentiableAt
  have d1 := b1 hBd (differentiable_const (1 : E →L[ℝ] E))
  have d2 := b1 hYd hYd
  have d4 := b1 hYd hQd'
  have d6 := b1 hYd d5
  have hd : HasFDerivAt (Mf i n w τ A B Ψ) (fderiv ℝ B u + fderiv ℝ (fun u => tr E (B u) 1) u + fderiv ℝ (fun u => tr E (Y u) (Y u)) u + fderiv ℝ Q u +
      fderiv ℝ (fun u => tr E (Y u) (Q u)) u + fderiv ℝ (fun u => ContinuousLinearMap.compL ℝ E E E (Q u) (Y u)) u +
      fderiv ℝ (fun u => tr E (Y u) (ContinuousLinearMap.compL ℝ E E E (Q u) (Y u))) u) u := by
    rw [hexp]
    exact (((((((hBd u).hasFDerivAt.add (d1 u).hasFDerivAt).const_add 1).add (d2 u).hasFDerivAt).add (hQd' u).hasFDerivAt).add (d4 u).hasFDerivAt).add
      (d5 u).hasFDerivAt).add (d6 u).hasFDerivAt
  rw [hd.fderiv]
  have hy0 := h.small'
  have hDB : ‖fderiv ℝ B u‖ ≤ c₀ * ω ^ 2 := h.Bbd.one' le_rfl u
  have hy2 : 0 ≤ c₀ * ω ^ 2 := (norm_nonneg _).trans hDB
  have g1 : ‖fderiv ℝ (fun u => tr E (B u) 1) u‖ ≤ c₀ * ω ^ 2 := by
    refine (norm_fderiv_bil_le (tr E) norm_tr_le (hBd u) (differentiableAt_const _)).trans ?_
    rw [fderiv_fun_const]
    simp only [Pi.zero_apply, norm_zero, mul_zero, add_zero]
    exact (mul_le_mul hDB n1 (norm_nonneg _) hy2).trans (mul_one _).le
  set y := c₀ * ω with hy
  set q0 := e + (12 * H * y + e' * (c₀ * ω ^ 2)) with hq0
  set q1 := (1 + c₀ * ω ^ 2) * e' + 40 * y * H with hq1
  have hq0n : 0 ≤ q0 := (norm_nonneg _).trans nQ
  have hq1n : 0 ≤ q1 := (norm_nonneg _).trans dQ
  have g2 : ‖fderiv ℝ (fun u => tr E (Y u) (Y u)) u‖ ≤ y * y + y * y :=
    (norm_fderiv_bil_le (tr E) norm_tr_le (hYd u) (hYd u)).trans (add_le_add (mul_le_mul (hYn u) nY (norm_nonneg _) hy0) (mul_le_mul nY (hYn u) (norm_nonneg _) hy0))
  have g4 : ‖fderiv ℝ (fun u => tr E (Y u) (Q u)) u‖ ≤ y * q0 + y * q1 :=
    (norm_fderiv_bil_le (tr E) norm_tr_le (hYd u) (hQd' u)).trans (add_le_add (mul_le_mul (hYn u) nQ (norm_nonneg _) hy0) (mul_le_mul nY dQ (norm_nonneg _) hy0))
  have g5 : ‖fderiv ℝ (fun u => ContinuousLinearMap.compL ℝ E E E (Q u) (Y u)) u‖ ≤ q1 * y + q0 * y :=
    (norm_fderiv_bil_le _ (ContinuousLinearMap.norm_compL_le ℝ E E E) (hQd' u) (hYd u)).trans
      (add_le_add (mul_le_mul dQ nY (norm_nonneg _) hq1n) (mul_le_mul nQ (hYn u) (norm_nonneg _) hq0n))
  have n5 : ‖ContinuousLinearMap.compL ℝ E E E (Q u) (Y u)‖ ≤ q0 * y :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul nQ nY (norm_nonneg _) hq0n)
  have g6 : ‖fderiv ℝ (fun u => tr E (Y u) (ContinuousLinearMap.compL ℝ E E E (Q u) (Y u))) u‖ ≤ y * (q0 * y) + y * (q1 * y + q0 * y) :=
    (norm_fderiv_bil_le (tr E) norm_tr_le (hYd u) (d5 u)).trans (add_le_add (mul_le_mul (hYn u) n5 (norm_nonneg _) hy0) (mul_le_mul nY g5 (norm_nonneg _) hy0))
  have tot : ∀ a b c d f g k : U →L[ℝ] (E →L[ℝ] E), ‖a + b + c + d + f + g + k‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖f‖ + ‖g‖ + ‖k‖ := fun a b c d f g k => by
    have h1 := norm_add_le (a + b + c + d + f + g) k
    have h2 := norm_add_le (a + b + c + d + f) g
    have h3 := norm_add_le (a + b + c + d) f
    have h4 := norm_add_le (a + b + c) d
    have h5 := norm_add_le (a + b) c
    have h6 := norm_add_le a b
    linarith
  refine (tot _ _ _ _ _ _ _).trans ?_
  have S1 := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hDB g1) g2) dQ) g4) g5) g6
  refine S1.trans ?_
  -- arithmetic
  have hc := h.c1
  have hω := h.ω0
  have hω1 := h.ω1
  have hsm : y ≤ 1 / 4 := h.small
  have hcc : c₀ ≤ c₀ ^ 2 := by nlinarith
  have hy2' : c₀ * ω ^ 2 ≤ 1 / 4 := h.sq_le.trans h.small
  have m1 : (1 + y) ^ 2 * (1 + c₀ * ω ^ 2) ≤ 2 := by
    calc (1 + y) ^ 2 * (1 + c₀ * ω ^ 2) ≤ (1 + 1 / 4) ^ 2 * (1 + 1 / 4) := by gcongr
      _ ≤ 2 := by norm_num
  have m2 : (1 + y) ^ 2 * q1 ≤ 2 * e' + 80 * (y * H) := by
    have a1 := mul_le_mul_of_nonneg_right m1 he'
    have a2 : (1 + y) ^ 2 ≤ 2 := (pow_le_pow_left₀ (by positivity) (by linarith : 1 + y ≤ 1 + 1 / 4) 2).trans (by norm_num)
    have a3 := mul_le_mul_of_nonneg_right a2 (by positivity : 0 ≤ 40 * (y * H))
    calc (1 + y) ^ 2 * q1 = (1 + y) ^ 2 * (1 + c₀ * ω ^ 2) * e' + (1 + y) ^ 2 * (40 * (y * H)) := by rw [hq1]; ring
      _ ≤ 2 * e' + 2 * (40 * (y * H)) := add_le_add a1 a3
      _ = _ := by ring
  have m3 : (2 * y + 2 * y ^ 2) * q0 ≤ 3 * (y * e) + 9 * (y * H) + 3 * y ^ 2 := by
    have a1 : 2 * y + 2 * y ^ 2 ≤ 3 * y := by nlinarith
    have a2 : y * (y * H) ≤ 1 / 4 * (y * H) := mul_le_mul_of_nonneg_right hsm (by positivity)
    have a3 : e' * (c₀ * ω ^ 2) ≤ 1 * y := mul_le_mul he1 h.sq_le hy2 zero_le_one
    have a4 := mul_le_mul_of_nonneg_left a3 hy0
    calc (2 * y + 2 * y ^ 2) * q0 ≤ 3 * y * q0 := mul_le_mul_of_nonneg_right a1 hq0n
      _ = 3 * (y * e) + 36 * (y * (y * H)) + 3 * (y * (e' * (c₀ * ω ^ 2))) := by rw [hq0]; ring
      _ ≤ _ := by linarith
  have b1 : y * H ≤ c₀ ^ 2 * (ω * H) := by rw [hy, mul_assoc]; gcongr
  have b2 : y * e ≤ c₀ ^ 2 * (ω * e) := by rw [hy, mul_assoc]; gcongr
  have b3 : y ^ 2 = c₀ ^ 2 * ω ^ 2 := by rw [hy]; ring
  have b4 : c₀ * ω ^ 2 ≤ c₀ ^ 2 * ω ^ 2 := by gcongr
  have p1 : 0 ≤ c₀ ^ 2 * (ω * H) := by positivity
  have p2 : 0 ≤ c₀ ^ 2 * (ω * e) := by positivity
  have p3 : 0 ≤ c₀ ^ 2 * ω ^ 2 := by positivity
  calc c₀ * ω ^ 2 + c₀ * ω ^ 2 + (y * y + y * y) + q1 + (y * q0 + y * q1) + (q1 * y + q0 * y) + (y * (q0 * y) + y * (q1 * y + q0 * y))
      = 2 * (c₀ * ω ^ 2) + 2 * y ^ 2 + (1 + y) ^ 2 * q1 + (2 * y + 2 * y ^ 2) * q0 := by ring
    _ ≤ 2 * e' + 100 * c₀ ^ 2 * (ω * H + ω ^ 2 + ω * e) := by linarith

theorem next_dmet (h : Mot i t n φ w τ A B c₀ ω) (hΨ : Slab i t Ψ H e e') (he1 : e' ≤ 1) (hs : Split i q t n) {S l : ℝ} (hS : 0 < S) (hl : S ≤ l) (v : U) :
    ‖fderiv ℝ (fun u => Kf (fun y => S • Ψ (l⁻¹ • y + φ (l⁻¹ • y))) (i u)) v‖ ≤ (2 * e' + 100 * c₀ ^ 2 * (ω * H + ω ^ 2 + ω * e)) / S := by
  have e1 : (fun u => Kf (fun y => S • Ψ (l⁻¹ • y + φ (l⁻¹ • y))) (i u)) = fun v => (S * l⁻¹) ^ 2 • Mf i n w τ A B Ψ (l⁻¹ • v) := funext (next_metric h hΨ S l)
  rw [e1, fderiv_scale, norm_smul]
  have hl0 : 0 < l := hS.trans_le hl
  have h1 : (S * l⁻¹) ≤ 1 := by rw [← div_eq_mul_inv]; exact (div_le_one hl0).2 hl
  have h2 : ‖(S * l⁻¹) ^ 2 * l⁻¹‖ ≤ S⁻¹ := by
    rw [Real.norm_of_nonneg (by positivity)]
    calc (S * l⁻¹) ^ 2 * l⁻¹ ≤ 1 * S⁻¹ := mul_le_mul (pow_le_one₀ (by positivity) h1) (inv_anti₀ hS hl) (by positivity) zero_le_one
      _ = _ := one_mul _
  have h3 := norm_dM_le h hΨ he1 hs (l⁻¹ • v)
  calc _ ≤ S⁻¹ * (2 * e' + 100 * c₀ ^ 2 * (ω * H + ω ^ 2 + ω * e)) := mul_le_mul h2 h3 (norm_nonneg _) (by positivity)
    _ = _ := by rw [div_eq_inv_mul]

/-- The metric of the next frame is bounded. -/
theorem next_met (h : Mot i t n φ w τ A B c₀ ω) (hΨ : Slab i t Ψ H e e') (hs : Split i q t n) {S l : ℝ} (hS : 0 < S) (hl : S ≤ l) (v : U) :
    ‖Kf (fun y => S • Ψ (l⁻¹ • y + φ (l⁻¹ • y))) (i v) - 1‖ ≤ 145 := by
  have n1 : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hl0 : 0 < l := hS.trans_le hl
  have h1 : (S * l⁻¹) ≤ 1 := by rw [← div_eq_mul_inv]; exact (div_le_one hl0).2 hl
  have hL : ‖(1 : E →L[ℝ] E) + (A (l⁻¹ • v) + B (l⁻¹ • v))‖ ≤ 2 := (norm_add_le _ _).trans (by linarith [h.Yn (l⁻¹ • v), h.small])
  have hK : ‖Kf Ψ (i (l⁻¹ • v + τ (l⁻¹ • v)) + w (l⁻¹ • v) • n)‖ ≤ 36 := by
    have tz : |t (i (l⁻¹ • v + τ (l⁻¹ • v)) + w (l⁻¹ • v) • n)| ≤ 4 := by
      have : t (i (l⁻¹ • v + τ (l⁻¹ • v)) + w (l⁻¹ • v) • n) = w (l⁻¹ • v) := by rw [map_add t, hs.t_i, map_smul, hs.t_n]; simp
      rw [this]; have := h.wbd.zero' (l⁻¹ • v); rw [Real.norm_eq_abs] at this; linarith [h.small]
    have h6 := hΨ.d1 hs tz
    exact (norm_adj_comp_le _ _).trans ((mul_le_mul h6 h6 (norm_nonneg _) (by norm_num)).trans (by norm_num))
  have hM : ‖Mf i n w τ A B Ψ (l⁻¹ • v)‖ ≤ 144 :=
    (norm_adj_comp_le _ _).trans ((mul_le_mul hL ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hK hL (norm_nonneg _) (by norm_num))) (norm_nonneg _)
      (by norm_num)).trans (by norm_num))
  rw [next_metric h hΨ]
  refine (norm_sub_le _ _).trans ?_
  have : ‖(S * l⁻¹) ^ 2 • Mf i n w τ A B Ψ (l⁻¹ • v)‖ ≤ 1 * 144 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (pow_le_one₀ (by positivity) h1) hM (norm_nonneg _) zero_le_one
  linarith

end ThickPoints.Qh
