import ThickPoints.QkGeom

/-!
# Step M13, finite dimension: the parts even in `t`, and the support

* `sq_even`: `|Ψ(u,0)-Ψ(v,t)|² + |Ψ(u,0)-Ψ(v,-t)|² = 2(|u-v|²+t²) + O(β²)`;
* `fderiv_even`: `DΨ(v,t) + DΨ(v,-t) - 2DΨ(v,0) = O(β√β)`, by interpolation between `O(β²)` for the function and `O(β)` for the second derivative;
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

theorem sq_even (h : Near Ψ β) (h0 : 0 ≤ β) (h1 : β ≤ 1 / 100) {u v : Space m} (huv : ‖u - v‖ ≤ 3) {t : ℝ} (ht : |t| ≤ 3) :
    |‖Ψ (pt u 0) - Ψ (pt v t)‖ ^ 2 + ‖Ψ (pt u 0) - Ψ (pt v (-t))‖ ^ 2 - 2 * (‖u - v‖ ^ 2 + t ^ 2)| ≤ 2000 * β ^ 2 := by
  have t9 : t ^ 2 ≤ 9 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
  have b2 : 0 ≤ β ^ 2 := sq_nonneg β
  have tb : β ^ 2 * t ^ 2 ≤ 9 * β ^ 2 := by nlinarith
  have v1 : |ver m (pt v 0)| ≤ 1 := by simp
  set N := fderiv ℝ Ψ (pt v 0) (eT m) with hN
  set X := Ψ (pt u 0) - Ψ (pt v 0) with hX
  have p1 := taylor_t h v1 ht
  have p2 := taylor_t h v1 (t := -t) (by rwa [abs_neg])
  rw [pt_add_smul, zero_add] at p1 p2
  rw [neg_sq] at p2
  set r1 := Ψ (pt v t) - Ψ (pt v 0) - t • N with hr1
  set r2 := Ψ (pt v (-t)) - Ψ (pt v 0) - (-t) • N with hr2
  have q1 := p1.trans tb
  have q2 := p2.trans tb
  have e1 : Ψ (pt u 0) - Ψ (pt v t) = (X - t • N) - r1 := by rw [hX, hr1]; abel
  have e2 : Ψ (pt u 0) - Ψ (pt v (-t)) = (X + t • N) - r2 := by rw [hX, hr2, neg_smul]; abel
  have hb := abs_le.1 (sq_base h h0 huv)
  rw [← hX] at hb
  have hn := base_sq h v (eT m)
  rw [norm_eT, ← hN, one_pow, mul_one] at hn
  have hNN := abs_le.1 hn
  have nX : ‖X‖ ≤ 4 := (abs_le_of_sq_le_sq' (by nlinarith [norm_nonneg (u - v)]) (by norm_num)).2
  have nN : ‖N‖ ≤ 2 := by simpa [norm_eT] using base_le h h0 h1 v (eT m)
  have ntN : ‖t • N‖ ≤ 6 := by
    rw [norm_smul, Real.norm_eq_abs]; exact (mul_le_mul ht nN (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have c1 : |⟪X - t • N, r1⟫| ≤ 10 * (9 * β ^ 2) := (abs_real_inner_le_norm _ _).trans (mul_le_mul ((norm_sub_le _ _).trans (by linarith)) q1 (norm_nonneg _) (by norm_num))
  have c2 : |⟪X + t • N, r2⟫| ≤ 10 * (9 * β ^ 2) := (abs_real_inner_le_norm _ _).trans (mul_le_mul ((norm_add_le _ _).trans (by linarith)) q2 (norm_nonneg _) (by norm_num))
  clear_value r1 r2 N X
  have b9 : 9 * β ^ 2 ≤ 1 := by nlinarith
  have s1 : ‖r1‖ ^ 2 ≤ 9 * β ^ 2 := by rw [sq]; exact (mul_le_mul_of_nonneg_left (q1.trans b9) (norm_nonneg _)).trans (by linarith)
  have s2 : ‖r2‖ ^ 2 ≤ 9 * β ^ 2 := by rw [sq]; exact (mul_le_mul_of_nonneg_left (q2.trans b9) (norm_nonneg _)).trans (by linarith)
  have par : ‖X - t • N‖ ^ 2 + ‖X + t • N‖ ^ 2 = 2 * ‖X‖ ^ 2 + 2 * (t ^ 2 * ‖N‖ ^ 2) := by
    rw [norm_sub_sq_real, norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  have e : ‖Ψ (pt u 0) - Ψ (pt v t)‖ ^ 2 + ‖Ψ (pt u 0) - Ψ (pt v (-t))‖ ^ 2 =
      2 * ‖X‖ ^ 2 + 2 * (t ^ 2 * ‖N‖ ^ 2) - 2 * ⟪X - t • N, r1⟫ - 2 * ⟪X + t • N, r2⟫ + ‖r1‖ ^ 2 + ‖r2‖ ^ 2 := by
    rw [e1, e2, norm_sub_sq_real (X - t • N), norm_sub_sq_real (X + t • N), ← par]; ring
  have f1 : |t ^ 2 * ‖N‖ ^ 2 - t ^ 2| ≤ 9 * β ^ 2 := by
    have : t ^ 2 * ‖N‖ ^ 2 - t ^ 2 = t ^ 2 * (‖N‖ ^ 2 - 1) := by ring
    rw [this, abs_mul, abs_of_nonneg (sq_nonneg t)]
    exact mul_le_mul t9 hn (abs_nonneg _) (by norm_num)
  rw [e]
  have z1 := sq_nonneg ‖r1‖
  have z2 := sq_nonneg ‖r2‖
  rw [abs_le] at c1 c2 f1 ⊢
  constructor <;> linarith [hb.1, hb.2]

theorem fderiv_even (h : Near Ψ β) (h0 : 0 < β) (h1 : β ≤ 1 / 100) (v : Space m) {t : ℝ} (ht : |t| ≤ 3) :
    ‖fderiv ℝ Ψ (pt v t) + fderiv ℝ Ψ (pt v (-t)) - (2 : ℝ) • fderiv ℝ Ψ (pt v 0)‖ ≤ 40 * (β * √β) := by
  have r0 : 0 < √β := Real.sqrt_pos.2 h0
  have rr : √β * √β = β := Real.mul_self_sqrt h0.le
  have r1 : √β ≤ 1 := by nlinarith
  have t9 : t ^ 2 ≤ 9 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
  have tb : β ^ 2 * t ^ 2 ≤ 9 * β ^ 2 := by nlinarith [sq_nonneg β]
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun x hx => ?_
  have nx : ‖√β • x‖ = √β := by rw [norm_smul, hx, mul_one, Real.norm_of_nonneg r0.le]
  have vx : |ver m (√β • x)| ≤ 1 := (abs_ver_le _).trans (nx.le.trans r1)
  -- the second difference
  have hP : ∀ y : Space (m + 1), |ver m y| ≤ 1 → ‖Ψ (y + t • eT m) + Ψ (y + (-t) • eT m) - (2 : ℝ) • Ψ y‖ ≤ 18 * β ^ 2 := fun y hy => by
    have p1 := (taylor_t h hy ht).trans tb
    have p2 := taylor_t h hy (t := -t) (by rwa [abs_neg])
    rw [neg_sq] at p2
    have e : Ψ (y + t • eT m) + Ψ (y + (-t) • eT m) - (2 : ℝ) • Ψ y =
        (Ψ (y + t • eT m) - Ψ y - t • fderiv ℝ Ψ y (eT m)) + (Ψ (y + (-t) • eT m) - Ψ y - (-t) • fderiv ℝ Ψ y (eT m)) := by module
    rw [e]
    exact (norm_add_le _ _).trans (by linarith [p2.trans tb])
  -- affine at three points
  have hA : ∀ s : ℝ, |s| ≤ 3 → ‖Ψ (pt v 0 + √β • x + s • eT m) - Ψ (pt v s) - fderiv ℝ Ψ (pt v s) (√β • x)‖ ≤ β ^ 2 := fun s hs => by
    have e : pt v 0 + √β • x + s • eT m = pt v s + √β • x := by rw [add_right_comm, pt_add_smul, zero_add]
    have h2 := affine h h0.le (p := pt v s) (y := pt v s) (z := pt v s + √β • x) (r := √β) (by rw [ver_pt]; linarith) (by rw [ver_pt]; linarith)
      (by rw [map_add, ver_pt]; exact (abs_add_le _ _).trans (by linarith)) (by simp) (by rw [add_sub_cancel_left, nx])
    rw [add_sub_cancel_left, nx, mul_assoc, rr, ← sq] at h2
    rwa [e]
  have a1 := hA t ht
  have a2 := hA (-t) (by rwa [abs_neg])
  have a3 := hA 0 (by simp)
  have b1 := hP (pt v 0) (by simp)
  have b2 := hP (pt v 0 + √β • x) (by rw [map_add, ver_pt, zero_add]; exact vx)
  rw [zero_smul, add_zero] at a3
  rw [pt_add_smul, pt_add_smul, zero_add, zero_add] at b1
  set D := fderiv ℝ Ψ (pt v t) + fderiv ℝ Ψ (pt v (-t)) - (2 : ℝ) • fderiv ℝ Ψ (pt v 0) with hD
  have e : √β • D x = (Ψ (pt v 0 + √β • x + t • eT m) + Ψ (pt v 0 + √β • x + (-t) • eT m) - (2 : ℝ) • Ψ (pt v 0 + √β • x)) - (Ψ (pt v t) + Ψ (pt v (-t)) - (2 : ℝ) • Ψ (pt v 0))
      - (Ψ (pt v 0 + √β • x + t • eT m) - Ψ (pt v t) - fderiv ℝ Ψ (pt v t) (√β • x)) - (Ψ (pt v 0 + √β • x + (-t) • eT m) - Ψ (pt v (-t)) - fderiv ℝ Ψ (pt v (-t)) (√β • x))
      + (2 : ℝ) • (Ψ (pt v 0 + √β • x) - Ψ (pt v 0) - fderiv ℝ Ψ (pt v 0) (√β • x)) := by
    rw [hD]
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, map_smul]
    module
  have n1 : ‖√β • D x‖ ≤ 40 * β ^ 2 := by
    rw [e]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add b2 b1)) a1)) a2)) (norm_smul_le _ _)).trans ?_
    rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  rw [norm_smul, Real.norm_of_nonneg r0.le] at n1
  refine le_of_mul_le_mul_left (n1.trans_eq ?_) r0
  calc 40 * β ^ 2 = 40 * β * β := by ring
    _ = 40 * β * (√β * √β) := by rw [rr]
    _ = _ := by ring

/-- Points at a distance larger than `2` have images at a distance larger than `1`. -/
theorem far (h : Near Ψ β) (h0 : 0 ≤ β) (h1 : β ≤ 1 / 100) {y z : Space (m + 1)} (hz : |ver m z| ≤ 1) (hyz : 2 < ‖z - y‖) : 1 < ‖Ψ z - Ψ y‖ := by
  by_contra hc
  rw [not_lt] at hc
  set L := fderiv ℝ Ψ (pt (hor m z) 0) with hL
  let e := L.toContinuousLinearEquivOfDetNeZero (h.inv _)
  have he : ∀ x, L (e.symm x) = x := fun x => e.apply_symm_apply x
  let R : L.NonlinearRightInverse :=
    { toFun := e.symm
      nnnorm := 4 / 3
      bound' := fun x => by
        have := le_base h h0 h1 (hor m z) (e.symm x)
        rw [← hL, he] at this
        simpa using this
      right_inv' := he }
  have hap : ApproximatesLinearOn Ψ L (closedBall z 2) (1 / 10) := fun x hx x' hx' => by
    have hv : ∀ w ∈ closedBall z 2, |ver m w| ≤ 4 ∧ ‖w - pt (hor m z) 0‖ ≤ 3 := fun w hw => by
      have h2 := mem_closedBall_iff_norm.1 hw
      have h3 := (abs_ver_le (w - z)).trans h2
      rw [map_sub] at h3
      constructor
      · have := abs_sub_abs_le_abs_sub (ver m w) (ver m z); linarith
      · have := norm_add_le (w - z) (z - pt (hor m z) 0)
        rw [sub_add_sub_cancel, norm_sub_base] at this; linarith
    refine (affine h h0 (by simp) (hv x' hx').1 (hv x hx).1 (hv x' hx').2 (hv x hx).2).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    push_cast; linarith
  have hs := hap.surjOn_closedBall_of_nonlinearRightInverse R zero_le_two Subset.rfl
  have hr : ((R.nnnorm : ℝ)⁻¹ - ((1 / 10 : ℝ≥0) : ℝ)) * 2 = 13 / 10 := by
    have : (R.nnnorm : ℝ) = 4 / 3 := by simp [R]
    rw [this]; push_cast; norm_num
  rw [hr] at hs
  obtain ⟨x, hx, hxy⟩ := hs (show Ψ y ∈ closedBall (Ψ z) (13 / 10) by rw [mem_closedBall_iff_norm, norm_sub_rev]; linarith)
  rw [h.bij.injective hxy, mem_closedBall_iff_norm, norm_sub_rev] at hx
  linarith

end ThickPoints.Qk
