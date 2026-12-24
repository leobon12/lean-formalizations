import ThickPoints.SkelRT8

/-! # Step M10, part 1: coordinates of `ℝ^(m+1)`, and the bounds of one motion `move w τ γ κ` in the slab `|t| ≤ 1`. -/

set_option autoImplicit false
noncomputable section
open Filter Topology Set
open PositiveQMetric
open scoped RealInnerProductSpace

namespace ThickPoints.Qj
open ThickPoints.RT8

variable {m : ℕ}

/-! ### Coordinates -/

theorem hor_apply (y : Space (m + 1)) (i : Fin m) : hor m y i = y i.castSucc := rfl

theorem ver_apply (y : Space (m + 1)) : ver m y = y (Fin.last m) := rfl

theorem pt_castSucc (u : Space m) (t : ℝ) (i : Fin m) : pt u t i.castSucc = u i := by
  have h : (Fin.castSucc i) ≠ Fin.last m := (Fin.castSucc_lt_last i).ne
  simp [pt, incl, eT, h]

theorem pt_last (u : Space m) (t : ℝ) : pt u t (Fin.last m) = t := by
  simp [pt, incl, eT]

@[simp] theorem hor_pt (u : Space m) (t : ℝ) : hor m (pt u t) = u := by
  ext i; rw [hor_apply, pt_castSucc]

@[simp] theorem ver_pt (u : Space m) (t : ℝ) : ver m (pt u t) = t := by rw [ver_apply, pt_last]

theorem norm_sq_split (y : Space (m + 1)) : ‖y‖ ^ 2 = ‖hor m y‖ ^ 2 + ver m y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [hor_apply, ver_apply]

theorem norm_hor_le (y : Space (m + 1)) : ‖hor m y‖ ≤ ‖y‖ :=
  le_of_sq_le_sq (by rw [norm_sq_split y]; nlinarith [sq_nonneg (ver m y)]) (norm_nonneg _)

theorem abs_ver_le (y : Space (m + 1)) : |ver m y| ≤ ‖y‖ :=
  le_of_sq_le_sq (by rw [norm_sq_split y, sq_abs]; nlinarith [sq_nonneg ‖hor m y‖]) (norm_nonneg _)

theorem norm_le_split (y : Space (m + 1)) : ‖y‖ ≤ ‖hor m y‖ + |ver m y| := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sq_split y, ← sq_abs (ver m y)]
  nlinarith [mul_nonneg (norm_nonneg (hor m y)) (abs_nonneg (ver m y))]

theorem norm_pt_zero_sub (u u' : Space m) : ‖pt u 0 - pt u' 0‖ ≤ ‖u - u'‖ := by
  refine (norm_le_split _).trans ?_
  simp [map_sub]

theorem smul_pt_zero {c : ℝ} (hc : c ≠ 0) (u : Space m) : c⁻¹ • pt (c • u) 0 = pt u 0 := by
  simp [pt, smul_smul, hc]

/-! ### Bounded derivatives -/

section Ck
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem ck_zero {k : ℕ} {f : E → F} {B : ℝ} (h : CkBound k f B) (x : E) : ‖f x‖ ≤ B := by
  simpa using h.2 0 (Nat.zero_le _) x

theorem ck_fderiv {k : ℕ} {f : E → F} {B : ℝ} (hk : 1 ≤ k) (h : CkBound k f B) (x : E) : ‖fderiv ℝ f x‖ ≤ B := by
  have := h.2 1 hk x
  rwa [show 1 = 0 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at this

theorem ck_lip {k : ℕ} {f : E → F} {B : ℝ} (hk : 1 ≤ k) (h : CkBound k f B) (x y : E) : ‖f x - f y‖ ≤ B * ‖x - y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => (h.1.differentiable (by simp [sm])) z) (fun z _ => ck_fderiv hk h z) (mem_univ y) (mem_univ x)

theorem ck_lip_fderiv {k : ℕ} {f : E → F} {B : ℝ} (hk : 2 ≤ k) (h : CkBound k f B) (x y : E) : ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ B * ‖x - y‖ := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := (h.1.of_le (by simp [sm]) : ContDiff ℝ 2 f).fderiv_right (by norm_num)
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hd.differentiable (by norm_num) z) (fun z _ => ?_) (mem_univ y) (mem_univ x)
  have := h.2 2 hk z
  rwa [show 2 = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, show 1 = 0 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at this

theorem ck_const_zero {k : ℕ} {B : ℝ} (hB : 0 ≤ B) : CkBound k (0 : E → F) B :=
  ⟨contDiff_const, fun j _ x => by simpa using hB⟩

theorem ck_smul {k : ℕ} {f : E → ℝ} {B c : ℝ} (hc : 0 ≤ c) (h : CkBound k f B) : CkBound k (fun x => c * f x) (c * B) := by
  refine ⟨contDiff_const.mul h.1, fun j hj x => ?_⟩
  have h1 : iteratedFDeriv ℝ j (fun x => c * f x) x = c • iteratedFDeriv ℝ j f x :=
    iteratedFDeriv_const_smul_apply (a := c) (f := f) ((h.1.of_le (by simp [sm])).contDiffAt)
  rw [h1, norm_smul, Real.norm_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (h.2 j hj x) hc

theorem ck_mono {k : ℕ} {f : E → F} {B B' : ℝ} (h : CkBound k f B) (hB : B ≤ B') : CkBound k f B' :=
  ⟨h.1, fun j hj x => (h.2 j hj x).trans hB⟩

end Ck

theorem gradient_sub_norm (w : Space m → ℝ) (x y : Space m) : ‖gradient w x - gradient w y‖ = ‖fderiv ℝ w x - fderiv ℝ w y‖ := by
  rw [gradient, gradient, ← map_sub, LinearIsometryEquiv.norm_map]

theorem gradient_norm (w : Space m → ℝ) (x : Space m) : ‖gradient w x‖ = ‖fderiv ℝ w x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

/-! ### One motion -/

/-- What is used of a motion: bounds of `Φ - id` in the slab `|t| ≤ 1`. -/
structure Step (D η : ℝ) (Φ : Space (m + 1) → Space (m + 1)) : Prop where
  ver : ∀ y, |ver m y| ≤ 1 → |ver m (Φ y) - ver m y| ≤ D * η
  hor : ∀ y, |RT8.ver m y| ≤ 1 → ‖hor m (Φ y) - hor m y‖ ≤ D * η ^ 2 + D * η * |RT8.ver m y|
  lip : ∀ y y', |RT8.ver m y| ≤ 1 → |RT8.ver m y'| ≤ 1 → ‖(Φ y - y) - (Φ y' - y')‖ ≤ D * η * ‖y - y'‖

theorem cutoff_eq_one {t : ℝ} (ht : |t| ≤ 1) : cutoff t = 1 := by
  refine cutoff.one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs]; exact ht

theorem move_slab (w : Space m → ℝ) (τ γ : Space m → Space m) (κ : Space m → ℝ) {y : Space (m + 1)} (hy : |ver m y| ≤ 1) :
    move w τ γ κ y = y + pt (τ (hor m y) - ver m y • (gradient w (hor m y) + γ (hor m y))) (w (hor m y) + ver m y * κ (hor m y)) := by
  rw [move, cutoff_eq_one hy, one_smul]

theorem ver_move (w : Space m → ℝ) (τ γ : Space m → Space m) (κ : Space m → ℝ) {y : Space (m + 1)} (hy : |ver m y| ≤ 1) :
    ver m (move w τ γ κ y) = ver m y + (w (hor m y) + ver m y * κ (hor m y)) := by
  rw [move_slab w τ γ κ hy, map_add, ver_pt]

theorem hor_move (w : Space m → ℝ) (τ γ : Space m → Space m) (κ : Space m → ℝ) {y : Space (m + 1)} (hy : |ver m y| ≤ 1) :
    hor m (move w τ γ κ y) = hor m y + (τ (hor m y) - ver m y • (gradient w (hor m y) + γ (hor m y))) := by
  rw [move_slab w τ γ κ hy, map_add, hor_pt]

theorem move_zero : move (0 : Space m → ℝ) 0 0 0 = id := by
  funext y
  have hg : gradient (0 : Space m → ℝ) (hor m y) = 0 := by
    rw [gradient, show (0 : Space m → ℝ) = fun _ => (0 : ℝ) from rfl, fderiv_fun_const]; simp
  simp [move, hg, pt]

/-- The bounds of one motion of size `η ≤ 1`. -/
theorem step_move {C η : ℝ} (hC : 0 ≤ C) (hη : 0 ≤ η) (hη1 : η ≤ 1) {w : Space m → ℝ} {τ γ : Space m → Space m} {κ : Space m → ℝ} (h : MoveBound w τ γ κ C η) :
    Step (8 * C) η (move w τ γ κ) := by
  obtain ⟨hw, hτ, hγ, hκ⟩ := h
  have hCη : 0 ≤ C * η := mul_nonneg hC hη
  have hsq : C * η ^ 2 ≤ C * η := by nlinarith
  have hsq0 : 0 ≤ C * η ^ 2 := by positivity
  have hG : ∀ u, ‖gradient w u + γ u‖ ≤ 2 * (C * η) := fun u => by
    have h1 := ck_fderiv (by norm_num) hw u
    rw [← gradient_norm] at h1
    have h2 := ck_zero hγ u
    exact (norm_add_le _ _).trans (by linarith)
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y y' hy hy' => ?_⟩
  · rw [ver_move _ _ _ _ hy, add_sub_cancel_left]
    have h1 := ck_zero hw (hor m y)
    have h2 := ck_zero hκ (hor m y)
    rw [Real.norm_eq_abs] at h1 h2
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    nlinarith [mul_le_mul hy h2 (abs_nonneg _) zero_le_one]
  · rw [hor_move _ _ _ _ hy, add_sub_cancel_left]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have h1 := ck_zero hτ (hor m y)
    nlinarith [mul_le_mul_of_nonneg_left (hG (hor m y)) (abs_nonneg (ver m y)), mul_nonneg hCη (abs_nonneg (ver m y))]
  · rw [move_slab _ _ _ _ hy, move_slab _ _ _ _ hy', add_sub_cancel_left, add_sub_cancel_left]
    set u := hor m y
    set u' := hor m y'
    set t := ver m y
    set t' := ver m y'
    have hu : ‖u - u'‖ ≤ ‖y - y'‖ := by simpa [u, u', map_sub] using norm_hor_le (y - y')
    have ht : |t - t'| ≤ ‖y - y'‖ := by simpa [t, t', map_sub] using abs_ver_le (y - y')
    set r := ‖y - y'‖
    have hr : 0 ≤ r := norm_nonneg _
    have lipτ : ‖τ u - τ u'‖ ≤ C * η * r := (ck_lip (by norm_num) hτ u u').trans (mul_le_mul hsq hu (norm_nonneg _) hCη)
    have lipw : |w u - w u'| ≤ C * η * r := by
      rw [← Real.norm_eq_abs]; exact (ck_lip (by norm_num) hw u u').trans (mul_le_mul_of_nonneg_left hu hCη)
    have lipκ : |κ u - κ u'| ≤ C * η * r := by
      rw [← Real.norm_eq_abs]; exact (ck_lip (by norm_num) hκ u u').trans (mul_le_mul hsq hu (norm_nonneg _) hCη)
    have lipG : ‖(gradient w u + γ u) - (gradient w u' + γ u')‖ ≤ 2 * (C * η * r) := by
      have h1 : ‖gradient w u - gradient w u'‖ ≤ C * η * r := by
        rw [gradient_sub_norm]; exact (ck_lip_fderiv (by norm_num) hw u u').trans (mul_le_mul_of_nonneg_left hu hCη)
      have h2 : ‖γ u - γ u'‖ ≤ C * η * r := (ck_lip (by norm_num) hγ u u').trans (mul_le_mul hsq hu (norm_nonneg _) hCη)
      rw [add_sub_add_comm]
      exact (norm_add_le _ _).trans (by linarith)
    have hκ0 : |κ u| ≤ C * η := by rw [← Real.norm_eq_abs]; exact (ck_zero hκ u).trans hsq
    refine (norm_le_split _).trans ?_
    rw [map_sub, map_sub, hor_pt, hor_pt, ver_pt, ver_pt]
    have e1 : (τ u - t • (gradient w u + γ u)) - (τ u' - t' • (gradient w u' + γ u'))
        = (τ u - τ u') - ((t - t') • (gradient w u + γ u) + t' • ((gradient w u + γ u) - (gradient w u' + γ u'))) := by
      rw [sub_smul, smul_sub]; abel
    have e2 : (w u + t * κ u) - (w u' + t' * κ u') = (w u - w u') + ((t - t') * κ u + t' * (κ u - κ u')) := by ring
    have b1 : ‖(τ u - t • (gradient w u + γ u)) - (τ u' - t' • (gradient w u' + γ u'))‖ ≤ 5 * (C * η * r) := by
      rw [e1]
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖(t - t') • (gradient w u + γ u)‖ ≤ r * (2 * (C * η)) := by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul ht (hG u) (norm_nonneg _) hr
      have h2 : ‖t' • ((gradient w u + γ u) - (gradient w u' + γ u'))‖ ≤ 1 * (2 * (C * η * r)) := by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul hy' lipG (norm_nonneg _) zero_le_one
      linarith [norm_add_le ((t - t') • (gradient w u + γ u)) (t' • ((gradient w u + γ u) - (gradient w u' + γ u')))]
    have b2 : |(w u + t * κ u) - (w u' + t' * κ u')| ≤ 3 * (C * η * r) := by
      rw [e2]
      have h1 : |(t - t') * κ u| ≤ r * (C * η) := by rw [abs_mul]; exact mul_le_mul ht hκ0 (abs_nonneg _) hr
      have h2 : |t' * (κ u - κ u')| ≤ 1 * (C * η * r) := by rw [abs_mul]; exact mul_le_mul hy' lipκ (abs_nonneg _) zero_le_one
      linarith [abs_add_le (w u - w u') ((t - t') * κ u + t' * (κ u - κ u')), abs_add_le ((t - t') * κ u) (t' * (κ u - κ u'))]
    linarith

end ThickPoints.Qj
