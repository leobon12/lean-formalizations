import ThickPoints.QhMetric

/-! # M7, part 6: `Φ = id + φ` is a diffeomorphism; second and third derivatives of the next frame -/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open Set

namespace ThickPoints.Qh

universe u
variable {U E : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {i : U →L[ℝ] E} {q : E →L[ℝ] U} {t : E →L[ℝ] ℝ} {n : E}

/-- What the step needs to know about the motion `Φ = id + φ` (`c₀ ω` is its size). -/
structure Mot (i : U →L[ℝ] E) (t : E →L[ℝ] ℝ) (n : E) (φ : E → E) (w : U → ℝ) (τ : U → U) (A B : U → E →L[ℝ] E) (c₀ ω : ℝ) : Prop where
  c1 : 1 ≤ c₀
  ω0 : 0 < ω
  small : c₀ * ω ≤ 1 / 4
  bd : CkBound 3 φ (c₀ * ω)
  dnn : ∀ y, |t y| < 1 → fderiv ℝ (fderiv ℝ φ) y n n = 0
  dz : ∀ u, fderiv ℝ φ (i u) = A u + B u
  anti : ∀ u, A u + ContinuousLinearMap.adjoint (A u) = 0
  Bbd : CkBound 1 B (c₀ * ω ^ 2)
  val : ∀ u, φ (i u) = i (τ u) + w u • n
  wbd : CkBound 1 w (c₀ * ω)
  τbd : CkBound 1 τ (c₀ * ω ^ 2)

variable {φ : E → E} {w : U → ℝ} {τ : U → U} {A B : U → E →L[ℝ] E} {c₀ ω : ℝ}

/-- `y ↦ y + φ(y)` is bijective if `‖Dφ‖ ≤ 1/4`. -/
theorem bijective_add (hd : Differentiable ℝ φ) (h : ∀ y, ‖fderiv ℝ φ y‖ ≤ 1 / 4) : Function.Bijective fun y => y + φ y := by
  have hl : ∀ x y, ‖φ y - φ x‖ ≤ 1 / 4 * ‖y - x‖ := fun x y =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z _ => hd z) (fun z _ => h z) (mem_univ x) (mem_univ y)
  constructor
  · intro x y hxy
    have e : y - x = -(φ y - φ x) := by
      have : x + φ x = y + φ y := hxy
      rw [neg_sub, sub_eq_sub_iff_add_eq_add, ← this, add_comm]
    have := hl x y
    rw [← norm_neg (φ y - φ x), ← e] at this
    have h0 : ‖y - x‖ = 0 := le_antisymm (by linarith [norm_nonneg (y - x)]) (norm_nonneg _)
    exact (sub_eq_zero.1 (norm_eq_zero.1 h0)).symm
  · intro y
    have hc : ContractingWith (1 / 4 : NNReal) fun x => y - φ x := by
      refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
      rw [dist_sub_left, dist_eq_norm, dist_eq_norm]
      simpa using hl b a
    refine ⟨hc.fixedPoint _, ?_⟩
    have : y - φ (hc.fixedPoint _) = hc.fixedPoint _ := hc.fixedPoint_isFixedPt
    show hc.fixedPoint _ + φ (hc.fixedPoint _) = y
    nth_rewrite 1 [← this]
    abel

theorem det_one_add_ne_zero {T : E →L[ℝ] E} (h : ‖T‖ < 1) : (1 + T).det ≠ 0 := by
  have h1 : IsUnit (1 + T) := by
    have := isUnit_one_sub_of_norm_lt_one (x := -T) (by rwa [norm_neg])
    rwa [sub_neg_eq_add] at this
  have h2 : IsUnit ((1 + T : E →L[ℝ] E) : E →ₗ[ℝ] E) := h1.map (ContinuousLinearMap.toLinearMapRingHom (R₁ := ℝ) (M₁ := E))
  exact (h2.map LinearMap.det).ne_zero

theorem Mot.small' (h : Mot i t n φ w τ A B c₀ ω) : 0 ≤ c₀ * ω := h.bd.nonneg

theorem Mot.contDiff (h : Mot i t n φ w τ A B c₀ ω) : ContDiff ℝ sm fun y => y + φ y := contDiff_id.add h.bd.1

theorem Mot.fderiv_eq (h : Mot i t n φ w τ A B c₀ ω) : fderiv ℝ (fun y => y + φ y) = fun y => 1 + fderiv ℝ φ y := by
  funext y
  exact ((hasFDerivAt_id y).add ((h.bd.1.differentiable (by simp)) y).hasFDerivAt).fderiv

theorem Mot.dd_eq (h : Mot i t n φ w τ A B c₀ ω) : fderiv ℝ (fderiv ℝ fun y => y + φ y) = fderiv ℝ (fderiv ℝ φ) := by
  rw [h.fderiv_eq]; funext y; exact fderiv_const_add 1

theorem Mot.d1 (h : Mot i t n φ w τ A B c₀ ω) (y : E) : ‖fderiv ℝ (fun y => y + φ y) y‖ ≤ 1 + c₀ * ω := by
  rw [h.fderiv_eq]
  exact (norm_add_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le (h.bd.one' (by norm_num) y))

theorem Mot.d2 (h : Mot i t n φ w τ A B c₀ ω) (y : E) : ‖iteratedFDeriv ℝ 2 (fun y => y + φ y) y‖ ≤ c₀ * ω := by
  rw [norm_iteratedFDeriv_two, h.dd_eq, ← norm_iteratedFDeriv_two]; exact h.bd.2 2 (by norm_num) y

theorem Mot.d3 (h : Mot i t n φ w τ A B c₀ ω) (y : E) : ‖iteratedFDeriv ℝ 3 (fun y => y + φ y) y‖ ≤ c₀ * ω := by
  have e : ∀ f : E → E, ‖iteratedFDeriv ℝ 3 f y‖ = ‖iteratedFDeriv ℝ 1 (fderiv ℝ (fderiv ℝ f)) y‖ := fun f => by
    rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
  rw [e, h.dd_eq, ← e]; exact h.bd.2 3 (by norm_num) y

/-- The point `y/l` stays in the slab. -/
theorem Mot.stay (h : Mot i t n φ w τ A B c₀ ω) (hs : Split i q t n) {l : ℝ} (hl : 8 ≤ l) {y : E} (hy : |t y| ≤ 4) :
    |t (l⁻¹ • y)| < 1 ∧ |t (l⁻¹ • y + φ (l⁻¹ • y))| ≤ 4 := by
  have h1 : |t (l⁻¹ • y)| ≤ 1 / 2 := by
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]; linarith
  have h2 : |t (φ (l⁻¹ • y))| ≤ 1 / 4 := (t.le_of_opNorm_le hs.norm_t _).trans (by rw [one_mul]; exact (h.bd.zero' _).trans h.small)
  refine ⟨by linarith, ?_⟩
  rw [map_add]
  linarith [abs_add_le (t (l⁻¹ • y)) (t (φ (l⁻¹ • y)))]

variable {Ψ : E → E} {H e e' : ℝ}

theorem scale_le {S l X : ℝ} (hS : 8 ≤ S) (hl : S ≤ l) (hX : 0 ≤ X) (j : ℕ) (hj : 2 ≤ j) : |S| * |l⁻¹| ^ j * X ≤ X / S := by
  have hS0 : 0 < S := by linarith
  have h1 : |l⁻¹| ≤ S⁻¹ := by rw [abs_inv, abs_of_pos (by linarith)]; exact inv_anti₀ hS0 hl
  have h2 : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h3 : |l⁻¹| ^ j ≤ S⁻¹ ^ 2 := (pow_le_pow_left₀ (abs_nonneg _) h1 j).trans (pow_le_pow_of_le_one (by positivity) h2 hj)
  rw [abs_of_pos hS0]
  calc S * |l⁻¹| ^ j * X ≤ S * S⁻¹ ^ 2 * X := by gcongr
    _ = X / S := by field_simp

theorem next_d2 (h : Mot i t n φ w τ A B c₀ ω) (hΨ : Slab i t Ψ H e e') (hs : Split i q t n) {S l : ℝ} (hS : 8 ≤ S) (hl : S ≤ l) {y : E} (hy : |t y| ≤ 4) :
    ‖iteratedFDeriv ℝ 2 (fun y => S • Ψ (l⁻¹ • y + φ (l⁻¹ • y))) y‖ ≤ (4 * H + 6 * (c₀ * ω)) / S := by
  have hst := (h.stay hs (hS.trans hl) hy).2
  have e := norm_iteratedFDeriv_scale (fun x => Ψ (x + φ x)) S l⁻¹ 2 y
  rw [e]
  refine (scale_le hS hl (norm_nonneg _) 2 le_rfl).trans ?_
  have hS0 : 0 < S := by linarith
  gcongr
  refine (norm_d2_comp_le (hΨ.smooth.of_le (by norm_num)) h.contDiff _).trans ?_
  have hH := hΨ.H0
  have p1 : ‖fderiv ℝ (fun y => y + φ y) (l⁻¹ • y)‖ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ((h.d1 _).trans (by linarith [h.small])) 2
  calc _ ≤ H * 2 ^ 2 + 6 * (c₀ * ω) := add_le_add (mul_le_mul (hΨ.d2 _ hst) p1 (by positivity) hH) (mul_le_mul (hΨ.d1 hs hst) (h.d2 _) (norm_nonneg _) (by norm_num))
    _ = _ := by ring

theorem next_d3 (h : Mot i t n φ w τ A B c₀ ω) (hΨ : Slab i t Ψ H e e') (hs : Split i q t n) {S l : ℝ} (hS : 8 ≤ S) (hl : S ≤ l) {y : E} (hy : |t y| ≤ 4) :
    ‖iteratedFDeriv ℝ 3 (fun y => S • Ψ (l⁻¹ • y + φ (l⁻¹ • y))) y‖ ≤ (4 * H + 6 * (c₀ * ω)) / S := by
  have hst := (h.stay hs (hS.trans hl) hy).2
  have e := norm_iteratedFDeriv_scale (fun x => Ψ (x + φ x)) S l⁻¹ 3 y
  rw [e]
  refine (scale_le hS hl (norm_nonneg _) 3 (by norm_num)).trans ?_
  have hS0 : 0 < S := by linarith
  gcongr
  refine (norm_d3_comp_le hΨ.smooth h.contDiff _).trans ?_
  have hH := hΨ.H0
  have hsm := h.small
  have hsm0 := h.small'
  have p0 : ‖fderiv ℝ (fun y => y + φ y) (l⁻¹ • y)‖ ≤ 5 / 4 := (h.d1 _).trans (by linarith)
  have p1 : ‖fderiv ℝ (fun y => y + φ y) (l⁻¹ • y)‖ ^ 3 ≤ (5 / 4) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) p0 3
  have r1 := mul_le_mul (hΨ.d3 _ hst) p1 (by positivity) hH
  have r2 := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hΨ.d2 _ hst) (by norm_num : (0 : ℝ) ≤ 3)) p0 (norm_nonneg _) (by positivity)) (h.d2 (l⁻¹ • y)) (norm_nonneg _) (by positivity)
  have r3 := mul_le_mul (hΨ.d1 hs hst) (h.d3 (l⁻¹ • y)) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 6)
  have r4 : H * (c₀ * ω) ≤ H * (1 / 4) := mul_le_mul_of_nonneg_left hsm hH
  refine (add_le_add (add_le_add r1 r2) r3).trans ?_
  nlinarith

theorem next_tt (h : Mot i t n φ w τ A B c₀ ω) (hΨ : Slab i t Ψ H e e') (hs : Split i q t n) {b : ℝ}
    (hb : ∀ y, |t y| ≤ 4 → ‖fderiv ℝ (fderiv ℝ Ψ) y n n‖ ≤ b) {S l : ℝ} (hS : 8 ≤ S) (hl : S ≤ l) {y : E} (hy : |t y| ≤ 4) :
    ‖fderiv ℝ (fderiv ℝ fun y => S • Ψ (l⁻¹ • y + φ (l⁻¹ • y))) y n n‖ ≤ (b + 3 * (c₀ * ω) * H) / S := by
  obtain ⟨hst1, hst⟩ := h.stay hs (hS.trans hl) hy
  have hS0 : 0 < S := by linarith
  have e1 := fderiv_scale (fun x => Ψ (x + φ x)) S l⁻¹
  have e2 := fderiv_scale (fderiv ℝ fun x => Ψ (x + φ x)) (S * l⁻¹) l⁻¹
  have e : fderiv ℝ (fderiv ℝ fun y => S • Ψ (l⁻¹ • y + φ (l⁻¹ • y))) y = (S * l⁻¹ * l⁻¹) • fderiv ℝ (fderiv ℝ fun x => Ψ (x + φ x)) (l⁻¹ • y) := by
    rw [e1, e2]
  rw [e, smul_apply, smul_apply, norm_smul, d2_comp_apply hΨ.smooth h.contDiff, h.dd_eq, h.dnn _ hst1, map_zero, add_zero]
  have hH := hΨ.H0
  have hsm := h.small
  have hsm0 := h.small'
  set T := fderiv ℝ (fderiv ℝ Ψ) (l⁻¹ • y + φ (l⁻¹ • y)) with hT
  set x := fderiv ℝ φ (l⁻¹ • y) n with hx
  have hTn : ‖T‖ ≤ H := by rw [hT, ← norm_iteratedFDeriv_two]; exact hΨ.d2 _ hst
  have hxn : ‖x‖ ≤ c₀ * ω := by
    refine ((fderiv ℝ φ (l⁻¹ • y)).le_of_opNorm_le (h.bd.one' (by norm_num) _) n).trans ?_
    exact mul_le_of_le_one_right hsm0 hs.norm_n
  have hv : fderiv ℝ (fun y => y + φ y) (l⁻¹ • y) n = n + x := by rw [h.fderiv_eq]; simp [hx]
  have hT2 : ∀ a b : E, ‖T a b‖ ≤ H * ‖a‖ * ‖b‖ := fun a b => (T.le_opNorm₂ a b).trans (by gcongr)
  have hw : ‖T (n + x) (n + x)‖ ≤ b + 3 * (c₀ * ω) * H := by
    have e3 : T (n + x) (n + x) = T n n + (T n x + T x n + T x x) := by simp only [map_add, add_apply]; abel
    have hn0 := norm_nonneg n
    have g1 : ‖T n x‖ ≤ H * 1 * (c₀ * ω) := (hT2 n x).trans (by gcongr; exact hs.norm_n)
    have g2 : ‖T x n‖ ≤ H * (c₀ * ω) * 1 := (hT2 x n).trans (by gcongr; exact hs.norm_n)
    have g3 : ‖T x x‖ ≤ H * (c₀ * ω) * 1 := (hT2 x x).trans (by gcongr; linarith)
    rw [e3]
    refine (norm_add_le _ _).trans ?_
    linarith [hb _ hst, norm_add₃_le (a := T n x) (b := T x n) (c := T x x)]
  rw [hv]
  have hs1 := scale_le hS hl (norm_nonneg (T (n + x) (n + x))) 2 le_rfl
  have e4 : ‖S * l⁻¹ * l⁻¹‖ = |S| * |l⁻¹| ^ 2 := by rw [Real.norm_eq_abs, abs_mul, abs_mul]; ring
  rw [e4]
  exact hs1.trans (by gcongr)

end ThickPoints.Qh
