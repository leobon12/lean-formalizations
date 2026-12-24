import ThickPoints.QkDefs

/-!
# Step M13, finite dimension: distances and derivatives of a map which is near to an isometry

For `Near Ψ β`, `β ≤ 1/100`:
* `inner_diff`, `sq_diff`: `⟨Ψz-Ψy, DΨ(z)h⟩ = ⟨z-y,h⟩ + O(β)`, `|Ψz-Ψy|² = |z-y|² + O(β)`;
* `sq_even`: `|Ψ(u,0)-Ψ(v,t)|² + |Ψ(u,0)-Ψ(v,-t)|² = 2(|u-v|²+t²) + O(β²)`;
* `fderiv_even`: `DΨ(v,t) + DΨ(v,-t) - 2DΨ(v,0) = O(β√β)`;
* `far`: `|z-y| > 2` implies `|Ψz-Ψy| > 1`.
-/

set_option autoImplicit false
noncomputable section
open Set Metric
open PositiveQMetric
open scoped RealInnerProductSpace NNReal

namespace ThickPoints.Qk
open RT8

variable {m : ℕ} {Ψ : Space (m + 1) → Space (m + 1)} {β : ℝ}

theorem Near.diff (h : Near Ψ β) : Differentiable ℝ Ψ := h.smooth.differentiable (by norm_num)

theorem Near.diff2 (h : Near Ψ β) : Differentiable ℝ (fderiv ℝ Ψ) := (h.smooth.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero

/-! ### The derivative at `t = 0` -/

theorem base_inner (h : Near Ψ β) (v : Space m) (x x' : Space (m + 1)) :
    |⟪fderiv ℝ Ψ (pt v 0) x, fderiv ℝ Ψ (pt v 0) x'⟫ - ⟪x, x'⟫| ≤ β ^ 2 * ‖x‖ * ‖x'‖ := by
  have e : ⟪fderiv ℝ Ψ (pt v 0) x, fderiv ℝ Ψ (pt v 0) x'⟫ - ⟪x, x'⟫ = ⟪(metric Ψ v - 1) x, x'⟫ := by
    have h1 := ContinuousLinearMap.adjoint_inner_left (fderiv ℝ Ψ (pt v 0)) x' (fderiv ℝ Ψ (pt v 0) x)
    simp only [metric, _root_.sub_apply, inner_sub_left, ContinuousLinearMap.comp_apply, one_apply_eq_self, h1]
  rw [e]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (((metric Ψ v - 1).le_opNorm x).trans (mul_le_mul_of_nonneg_right (h.met v) (norm_nonneg _))) (norm_nonneg _))

theorem base_sq (h : Near Ψ β) (v : Space m) (x : Space (m + 1)) : |‖fderiv ℝ Ψ (pt v 0) x‖ ^ 2 - ‖x‖ ^ 2| ≤ β ^ 2 * ‖x‖ ^ 2 := by
  have := base_inner h v x x
  rwa [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, mul_assoc, ← sq] at this

theorem base_le (h : Near Ψ β) (h0 : 0 ≤ β) (h1 : β ≤ 1 / 100) (v : Space m) (x : Space (m + 1)) : ‖fderiv ℝ Ψ (pt v 0) x‖ ≤ 2 * ‖x‖ := by
  have h2 := abs_le.1 (base_sq h v x)
  have h3 : β ^ 2 * ‖x‖ ^ 2 ≤ 1 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  exact (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖x‖]) (by positivity)).2

theorem le_base (h : Near Ψ β) (h0 : 0 ≤ β) (h1 : β ≤ 1 / 100) (v : Space m) (x : Space (m + 1)) : ‖x‖ ≤ 4 / 3 * ‖fderiv ℝ Ψ (pt v 0) x‖ := by
  have h2 := abs_le.1 (base_sq h v x)
  have h3 : β ^ 2 * ‖x‖ ^ 2 ≤ 1 / 100 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  exact (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖x‖]) (by positivity)).2

/-- `Ψ` is close to affine near `p`. -/
theorem affine (h : Near Ψ β) (h0 : 0 ≤ β) {p y z : Space (m + 1)} {r : ℝ} (hp : |ver m p| ≤ 4) (hy : |ver m y| ≤ 4) (hz : |ver m z| ≤ 4) (hyp : ‖y - p‖ ≤ r) (hzp : ‖z - p‖ ≤ r) :
    ‖Ψ z - Ψ y - fderiv ℝ Ψ p (z - y)‖ ≤ β * r * ‖z - y‖ := by
  refine ((convex_strip (m := m) 4).inter (convex_closedBall p r)).norm_image_sub_le_of_norm_fderiv_le' (fun x _ => h.diff x) (fun x hx => ?_)
    ⟨hy, mem_closedBall_iff_norm.2 hyp⟩ ⟨hz, mem_closedBall_iff_norm.2 hzp⟩
  exact (h.lip x p hx.1 hp).trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hx.2) h0)

/-! ### Distances, first order -/

theorem norm_sub_base (y : Space (m + 1)) : ‖y - pt (hor m y) 0‖ = |ver m y| := by
  rw [eq_add_ver, norm_smul, norm_eT, mul_one, Real.norm_eq_abs]

theorem inner_diff (h : Near Ψ β) (h0 : 0 ≤ β) (h1 : β ≤ 1 / 100) {y z : Space (m + 1)} (hy : |ver m y| ≤ 4) (hz : |ver m z| ≤ 4) (hyz : ‖z - y‖ ≤ 3) (x : Space (m + 1)) :
    |⟪Ψ z - Ψ y, fderiv ℝ Ψ z x⟫ - ⟪z - y, x⟫| ≤ 200 * β * ‖x‖ := by
  set p := pt (hor m y) 0 with hp
  have p4 : |ver m p| ≤ 4 := by rw [hp, ver_pt]; norm_num
  have e1 : ‖y - p‖ ≤ 7 := by rw [hp, norm_sub_base]; linarith
  have e2 : ‖z - p‖ ≤ 7 := by
    have := norm_add_le (z - y) (y - p)
    rw [sub_add_sub_cancel] at this
    have e3 : ‖y - p‖ ≤ 4 := by rw [hp, norm_sub_base]; exact hy
    linarith
  set ρ := Ψ z - Ψ y - fderiv ℝ Ψ p (z - y) with hρ
  set σ := fderiv ℝ Ψ z x - fderiv ℝ Ψ p x with hσ
  have a1 : ‖ρ‖ ≤ β * 21 := (affine h h0 p4 hy hz e1 e2).trans (by nlinarith)
  have a2 : ‖σ‖ ≤ β * 7 * ‖x‖ := by
    have := (fderiv ℝ Ψ z - fderiv ℝ Ψ p).le_opNorm x
    refine this.trans (mul_le_mul_of_nonneg_right ((h.lip z p hz p4).trans (mul_le_mul_of_nonneg_left e2 h0)) (norm_nonneg _))
  have b1 := base_inner h (hor m y) (z - y) x
  have b2 : ‖fderiv ℝ Ψ p (z - y)‖ ≤ 6 := (base_le h h0 h1 _ _).trans (by linarith)
  have b3 : ‖fderiv ℝ Ψ p x‖ ≤ 2 * ‖x‖ := base_le h h0 h1 _ _
  have e : ⟪Ψ z - Ψ y, fderiv ℝ Ψ z x⟫ - ⟪z - y, x⟫ = (⟪fderiv ℝ Ψ p (z - y), fderiv ℝ Ψ p x⟫ - ⟪z - y, x⟫) + ⟪fderiv ℝ Ψ p (z - y), σ⟫ + ⟪ρ, fderiv ℝ Ψ p x⟫ + ⟪ρ, σ⟫ := by
    have e1 : Ψ z - Ψ y = fderiv ℝ Ψ p (z - y) + ρ := by rw [hρ]; abel
    have e2 : fderiv ℝ Ψ z x = fderiv ℝ Ψ p x + σ := by rw [hσ]; abel
    rw [e1, e2]; simp only [inner_add_left, inner_add_right]; ring
  have hx := norm_nonneg x
  have c1 : |⟪fderiv ℝ Ψ p (z - y), fderiv ℝ Ψ p x⟫ - ⟪z - y, x⟫| ≤ β * ‖x‖ := b1.trans (by
    refine mul_le_mul_of_nonneg_right ?_ hx
    have : β ^ 2 * ‖z - y‖ ≤ β ^ 2 * 3 := mul_le_mul_of_nonneg_left hyz (sq_nonneg _)
    nlinarith)
  have c2 : |⟪fderiv ℝ Ψ p (z - y), σ⟫| ≤ 6 * (β * 7 * ‖x‖) := (abs_real_inner_le_norm _ _).trans (mul_le_mul b2 a2 (norm_nonneg _) (by norm_num))
  have c3 : |⟪ρ, fderiv ℝ Ψ p x⟫| ≤ β * 21 * (2 * ‖x‖) := (abs_real_inner_le_norm _ _).trans (mul_le_mul a1 b3 (norm_nonneg _) (by positivity))
  have c4 : |⟪ρ, σ⟫| ≤ 1 * (β * 7 * ‖x‖) := (abs_real_inner_le_norm _ _).trans (mul_le_mul (a1.trans (by linarith)) a2 (norm_nonneg _) (by norm_num))
  have hβx : 0 ≤ β * ‖x‖ := mul_nonneg h0 hx
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ((add_le_add_left (add_le_add_left (abs_add_le _ _) _) _).trans ?_))
  linarith

theorem sq_diff (h : Near Ψ β) (h0 : 0 ≤ β) (h1 : β ≤ 1 / 100) {y z : Space (m + 1)} (hy : |ver m y| ≤ 4) (hz : |ver m z| ≤ 4) (hyz : ‖z - y‖ ≤ 3) :
    |‖Ψ z - Ψ y‖ ^ 2 - ‖z - y‖ ^ 2| ≤ 1000 * β := by
  set p := pt (hor m y) 0 with hp
  have p4 : |ver m p| ≤ 4 := by rw [hp, ver_pt]; norm_num
  have e1 : ‖y - p‖ ≤ 7 := by rw [hp, norm_sub_base]; linarith
  have e2 : ‖z - p‖ ≤ 7 := by
    have := norm_add_le (z - y) (y - p)
    rw [sub_add_sub_cancel] at this
    have e3 : ‖y - p‖ ≤ 4 := by rw [hp, norm_sub_base]; exact hy
    linarith
  set ρ := Ψ z - Ψ y - fderiv ℝ Ψ p (z - y) with hρ
  have a1 : ‖ρ‖ ≤ β * 21 := (affine h h0 p4 hy hz e1 e2).trans (by nlinarith)
  have b1 := base_sq h (hor m y) (z - y)
  have b2 : ‖fderiv ℝ Ψ p (z - y)‖ ≤ 6 := (base_le h h0 h1 _ _).trans (by linarith)
  have e : ‖Ψ z - Ψ y‖ ^ 2 - ‖z - y‖ ^ 2 = (‖fderiv ℝ Ψ p (z - y)‖ ^ 2 - ‖z - y‖ ^ 2) + 2 * ⟪fderiv ℝ Ψ p (z - y), ρ⟫ + ‖ρ‖ ^ 2 := by
    have e1 : Ψ z - Ψ y = fderiv ℝ Ψ p (z - y) + ρ := by rw [hρ]; abel
    rw [e1, norm_add_sq_real]; ring
  have c1 : |‖fderiv ℝ Ψ p (z - y)‖ ^ 2 - ‖z - y‖ ^ 2| ≤ β := b1.trans (by
    have : β ^ 2 * ‖z - y‖ ^ 2 ≤ β ^ 2 * 9 := mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg (z - y)]) (sq_nonneg _)
    nlinarith)
  have c2 : |⟪fderiv ℝ Ψ p (z - y), ρ⟫| ≤ 6 * (β * 21) := (abs_real_inner_le_norm _ _).trans (mul_le_mul b2 a1 (norm_nonneg _) (by norm_num))
  have c3 : ‖ρ‖ ^ 2 ≤ β * 21 := by nlinarith [norm_nonneg ρ]
  rw [e]
  rw [abs_le] at c1 c2 ⊢
  constructor <;> nlinarith [sq_nonneg ‖ρ‖]

/-! ### Distances, second order -/

/-- Second-order Taylor formula in the direction `t`. -/
theorem taylor_t (h : Near Ψ β) {y : Space (m + 1)} (hy : |ver m y| ≤ 1) {t : ℝ} (ht : |t| ≤ 3) : ‖Ψ (y + t • eT m) - Ψ y - t • fderiv ℝ Ψ y (eT m)‖ ≤ β ^ 2 * t ^ 2 := by
  have hs : ∀ x ∈ Icc (-|t|) |t|, |ver m (y + x • eT m)| ≤ 4 := fun x hx => by
    rw [map_add, map_smul, ver_eT, smul_eq_mul, mul_one]
    exact (abs_add_le _ _).trans (by linarith [abs_le.2 hx])
  have m0 : (0 : ℝ) ∈ Icc (-|t|) |t| := ⟨by simp, abs_nonneg t⟩
  have mt : t ∈ Icc (-|t|) |t| := ⟨neg_abs_le t, le_abs_self t⟩
  have hl : ∀ x : ℝ, HasDerivAt (fun x : ℝ => y + x • eT m) (eT m) x := fun x => by simpa using ((hasDerivAt_id x).smul_const (eT m)).const_add y
  have h1 : ∀ x ∈ Icc (-|t|) |t|, ‖fderiv ℝ Ψ (y + x • eT m) (eT m) - fderiv ℝ Ψ y (eT m)‖ ≤ β ^ 2 * |t| := fun x hx => by
    have d1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => fderiv ℝ Ψ (y + x • eT m) (eT m)) (fderiv ℝ (fderiv ℝ Ψ) (y + x • eT m) (eT m) (eT m)) x := fun x =>
      ((h.diff2 _).hasFDerivAt.comp_hasDerivAt x (hl x)).clm_apply (hasDerivAt_const x (eT m)) |>.congr_deriv (by simp)
    have := (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_hasDerivWithin_le (fun x _ => (d1 x).hasDerivWithinAt) (fun x hx => h.dtt _ (hs x hx)) m0 hx
    simp only [zero_smul, add_zero, sub_zero, Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_left (abs_le.2 hx) (sq_nonneg _))
  have d2 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Ψ (y + x • eT m) - x • fderiv ℝ Ψ y (eT m)) (fderiv ℝ Ψ (y + x • eT m) (eT m) - fderiv ℝ Ψ y (eT m)) x := fun x => by
    exact (((h.diff _).hasFDerivAt.comp_hasDerivAt x (hl x)).sub ((hasDerivAt_id x).smul_const (fderiv ℝ Ψ y (eT m)))).congr_deriv (by rw [one_smul])
  have := (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_hasDerivWithin_le (fun x _ => (d2 x).hasDerivWithinAt) h1 m0 mt
  simp only [zero_smul, add_zero, sub_zero, Real.norm_eq_abs] at this
  rw [sub_right_comm]
  exact this.trans_eq (by rw [mul_assoc, ← sq, sq_abs])

/-- Distances on the surface `t = 0` are Euclidean to second order. -/
theorem sq_base (h : Near Ψ β) (h0 : 0 ≤ β) {u v : Space m} (huv : ‖u - v‖ ≤ 3) : |‖Ψ (pt u 0) - Ψ (pt v 0)‖ ^ 2 - ‖u - v‖ ^ 2| ≤ 200 * β ^ 2 := by
  set w := pt (u - v) 0 with hw
  have nw : ‖w‖ = ‖u - v‖ := norm_pt_zero _
  have hp : ∀ x : ℝ, pt v 0 + x • w = pt (v + x • (u - v)) 0 := fun x => pt_line _ _ _
  set c : ℝ → Space (m + 1) := fun x => fderiv ℝ Ψ (pt v 0 + x • w) w with hc
  have c0 : c 0 = fderiv ℝ Ψ (pt v 0) w := by simp [hc]
  have hcs : ∀ x, |‖c x‖ ^ 2 - ‖w‖ ^ 2| ≤ β ^ 2 * ‖w‖ ^ 2 := fun x => by simp only [hc]; rw [hp]; exact base_sq h _ _
  have w9 : ‖w‖ ^ 2 ≤ 9 := by rw [nw]; nlinarith [norm_nonneg (u - v)]
  have hw0 : β ^ 2 * ‖w‖ ^ 2 ≤ 9 * β ^ 2 := by nlinarith [sq_nonneg β]
  have hcl : ∀ x ∈ Icc (0 : ℝ) 1, ‖c x - c 0‖ ≤ β * 9 := fun x hx => by
    have h1 := (fderiv ℝ Ψ (pt v 0 + x • w) - fderiv ℝ Ψ (pt v 0)).le_opNorm w
    rw [_root_.sub_apply] at h1
    rw [c0]
    have h2 := h.lip (pt v 0 + x • w) (pt v 0) (by rw [hp, ver_pt]; norm_num) (by rw [ver_pt]; norm_num)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hx.1] at h2
    have h3 : x * ‖w‖ ≤ ‖w‖ := mul_le_of_le_one_left (norm_nonneg _) hx.2
    calc _ ≤ _ := h1
      _ ≤ β * ‖w‖ * ‖w‖ := mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_left h3 h0)) (norm_nonneg _)
      _ ≤ β * 9 := by nlinarith
  have hci : ∀ x ∈ Icc (0 : ℝ) 1, |⟪c 0, c x⟫ - ‖c 0‖ ^ 2| ≤ 50 * β ^ 2 := fun x hx => by
    have e := norm_sub_sq_real (c x) (c 0)
    rw [real_inner_comm] at e
    have h1 := abs_le.1 (hcs x)
    have h2 := abs_le.1 (hcs 0)
    have h3 : ‖c x - c 0‖ ^ 2 ≤ (β * 9) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hcl x hx) 2
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ‖c x - c 0‖]
  have hl : ∀ x : ℝ, HasDerivAt (fun x : ℝ => pt v 0 + x • w) w x := fun x => by simpa using ((hasDerivAt_id x).smul_const w).const_add (pt v 0)
  have d : ∀ x : ℝ, HasDerivAt (fun x : ℝ => ⟪c 0, Ψ (pt v 0 + x • w)⟫ - x * ‖c 0‖ ^ 2) (⟪c 0, c x⟫ - ‖c 0‖ ^ 2) x := fun x => by
    have h1 := (hasDerivAt_const x (c 0)).inner ℝ ((h.diff _).hasFDerivAt.comp_hasDerivAt x (hl x))
    have h2 := h1.sub ((hasDerivAt_id x).mul_const (‖c 0‖ ^ 2))
    exact h2.congr_deriv (by simp [hc])
  have key := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (fun x _ => (d x).hasDerivWithinAt) hci (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have eu : pt v 0 + w = pt u 0 := by have := hp 1; simpa using this
  simp only [one_smul, zero_smul, add_zero, eu, one_mul, zero_mul, sub_zero, norm_one, mul_one, Real.norm_eq_abs] at key
  have key2 : |⟪c 0, Ψ (pt u 0) - Ψ (pt v 0)⟫ - ‖c 0‖ ^ 2| ≤ 50 * β ^ 2 := by
    rw [inner_sub_right]; rwa [sub_right_comm] at key
  have a1 : ‖Ψ (pt u 0) - Ψ (pt v 0) - c 0‖ ≤ β * 9 := by
    have h1 := affine h h0 (p := pt v 0) (y := pt v 0) (z := pt u 0) (r := 3) (by simp) (by simp) (by simp) (by simp) (by rw [pt_sub_pt, sub_zero, norm_pt_zero]; exact huv)
    rw [pt_sub_pt, sub_zero, ← hw, ← c0] at h1
    refine h1.trans ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by rw [nw]; linarith) h0
  have e := norm_sub_sq_real (Ψ (pt u 0) - Ψ (pt v 0)) (c 0)
  rw [real_inner_comm] at e
  have h3 : ‖Ψ (pt u 0) - Ψ (pt v 0) - c 0‖ ^ 2 ≤ (β * 9) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) a1 2
  have h2 := abs_le.1 (hcs 0)
  rw [abs_le] at key2 ⊢
  rw [← nw]
  constructor <;> nlinarith [sq_nonneg ‖Ψ (pt u 0) - Ψ (pt v 0) - c 0‖]

end ThickPoints.Qk
