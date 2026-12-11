import ConformalDimension.Brouwer.NoRetraction

/-!
# B3–B4: the smooth ray retraction and Brouwer's theorem for C¹ self-maps of the unit ball

Packet PA-6, blueprint A §A9.2 (B3, B4). For `f : E → E` with `f x ≠ x`, the ray from `f x` through `x` leaves the
closed unit ball at `rayRet f x = f x + t (x - f x)`, where `t` is the larger root of `a t² + 2 b t + c = 0`,
`a = ‖x - f x‖²`, `b = ⟪f x, x - f x⟫`, `c = ‖f x‖² - 1`. The algebra is a port of `rhoPt`, `norm_rhoPt`,
`rhoPt_of_mem_sphere` of `InteractingSLE/Foundations/Topology/Jordan/Brouwer.lean` (Phase 3) from the plane to
every finite-dimensional real inner product space, with the map defined on all of `E` (not only on the ball), plus
the two new facts needed for smoothness: on the closed ball `a > 0` and the discriminant is `> 0`, so `rayRet f` is
C¹ on an open neighbourhood of the ball. With B2 this gives B4.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Metric Set Filter Topology
open scoped RealInnerProductSpace

namespace ConformalDimension.Brouwer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Ray

variable (f : E → E)

/-- Quadratic coefficient `a = ‖x - f x‖²`. -/
def rayA (x : E) : ℝ := ‖x - f x‖ ^ 2

/-- Coefficient `b = ⟪f x, x - f x⟫`. -/
def rayB (x : E) : ℝ := ⟪f x, x - f x⟫

/-- Coefficient `c = ‖f x‖² - 1`. -/
def rayC (x : E) : ℝ := ‖f x‖ ^ 2 - 1

/-- Discriminant `b² - a c`. -/
def rayDisc (x : E) : ℝ := rayB f x ^ 2 - rayA f x * rayC f x

/-- The larger root `t = (-b + √(b² - a c)) / a`. -/
def rayT (x : E) : ℝ := (-rayB f x + √(rayDisc f x)) / rayA f x

/-- The exit point `f x + t (x - f x)` of the ray from `f x` through `x`. -/
def rayRet (x : E) : E := f x + rayT f x • (x - f x)

variable {f}

omit [InnerProductSpace ℝ E] in
theorem rayA_pos {x : E} (hne : f x ≠ x) : 0 < rayA f x := by
  rw [rayA]
  exact pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))) 2

/-- `a + 2 b + c = ‖x‖² - 1`. -/
theorem rayA_add_two_rayB_add_rayC (x : E) :
    rayA f x + 2 * rayB f x + rayC f x = ‖x‖ ^ 2 - 1 := by
  have hx : x = (x - f x) + f x := by abel
  have h := norm_add_sq_real (x - f x) (f x)
  rw [← hx] at h
  rw [rayA, rayB, rayC, h, real_inner_comm]
  ring

/-- On the closed unit ball, for a self-map without fixed point there, the discriminant is positive. -/
theorem rayDisc_pos {x : E} (hx : ‖x‖ ≤ 1) (hf : ‖f x‖ ≤ 1) (hne : f x ≠ x) : 0 < rayDisc f x := by
  have ha := rayA_pos hne
  have hc : rayC f x ≤ 0 := by
    rw [rayC, sub_nonpos]
    nlinarith [norm_nonneg (f x)]
  have hsum := rayA_add_two_rayB_add_rayC (f := f) x
  have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  rw [rayDisc]
  rcases hc.lt_or_eq with hc | hc
  · nlinarith [sq_nonneg (rayB f x), mul_pos ha (neg_pos.2 hc)]
  · have hb : rayB f x < 0 := by linarith
    rw [hc, mul_zero, sub_zero]
    nlinarith [mul_pos_of_neg_of_neg hb hb]

/-- The exit point has norm `1` wherever `a > 0` and the discriminant is nonnegative. -/
theorem norm_rayRet {x : E} (ha : 0 < rayA f x) (hΔ : 0 ≤ rayDisc f x) : ‖rayRet f x‖ = 1 := by
  have hsq : (√(rayDisc f x)) ^ 2 = rayDisc f x := Real.sq_sqrt hΔ
  have hnormsq : ‖rayRet f x‖ ^ 2 = 1 := by
    rw [rayRet, norm_add_sq_real, norm_smul, real_inner_smul_right]
    have hBe : ⟪f x, x - f x⟫ = rayB f x := rfl
    have hCe : ‖f x‖ ^ 2 = rayC f x + 1 := by rw [rayC]; ring
    have hnd : ‖x - f x‖ ^ 2 = rayA f x := rfl
    rw [hBe, hCe, Real.norm_eq_abs, mul_pow, sq_abs, hnd, rayT]
    field_simp
    rw [rayDisc] at hsq ⊢
    nlinarith [hsq, ha]
  have := norm_nonneg (rayRet f x)
  nlinarith [hnormsq, this]

/-- On the unit sphere the exit point is `x` itself. -/
theorem rayRet_of_norm_eq_one {x : E} (hx : ‖x‖ = 1) (hf : ‖f x‖ ≤ 1) (hne : f x ≠ x) :
    rayRet f x = x := by
  have ha := rayA_pos hne
  have hkey : rayA f x + 2 * rayB f x + rayC f x = 0 := by
    rw [rayA_add_two_rayB_add_rayC, hx]; norm_num
  have hApB : rayA f x + rayB f x = 1 - ⟪x, f x⟫ := by
    have h1 : rayA f x = ⟪x - f x, x - f x⟫ := (real_inner_self_eq_norm_sq _).symm
    rw [h1, rayB, ← inner_add_left, sub_add_cancel, inner_sub_right, real_inner_self_eq_norm_sq, hx]
    norm_num
  have hcs : ⟪x, f x⟫ ≤ 1 := by
    calc ⟪x, f x⟫ ≤ ‖x‖ * ‖f x‖ := real_inner_le_norm _ _
      _ ≤ 1 * 1 := by rw [hx]; exact mul_le_mul le_rfl hf (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hAB : 0 ≤ rayA f x + rayB f x := by rw [hApB]; linarith
  have hdisc : rayDisc f x = (rayA f x + rayB f x) ^ 2 := by
    rw [rayDisc]; linear_combination (-rayA f x) * hkey
  have hsqrt : √(rayDisc f x) = rayA f x + rayB f x := by rw [hdisc, Real.sqrt_sq hAB]
  have ht1 : rayT f x = 1 := by
    rw [rayT, hsqrt, show -rayB f x + (rayA f x + rayB f x) = rayA f x by ring, div_self ha.ne']
  rw [rayRet, ht1, one_smul]
  abel

/-- `rayRet f` is C¹ near every point where `a > 0` and the discriminant is positive. -/
theorem contDiffAt_rayRet (hf : ContDiff ℝ 1 f) {x : E} (ha : 0 < rayA f x) (hΔ : 0 < rayDisc f x) :
    ContDiffAt ℝ 1 (rayRet f) x := by
  have hd : ContDiff ℝ 1 fun y : E => y - f y := contDiff_id.sub hf
  have hA : ContDiff ℝ 1 (rayA f) := (contDiff_norm_sq ℝ).comp hd
  have hB : ContDiff ℝ 1 (rayB f) := hf.inner ℝ hd
  have hC : ContDiff ℝ 1 (rayC f) := ((contDiff_norm_sq ℝ).comp hf).sub contDiff_const
  have hD : ContDiff ℝ 1 (rayDisc f) := (hB.pow 2).sub (hA.mul hC)
  have hT : ContDiffAt ℝ 1 (rayT f) x :=
    (hB.contDiffAt.neg.add (hD.contDiffAt.sqrt hΔ.ne')).div hA.contDiffAt ha.ne'
  exact hf.contDiffAt.add (hT.smul hd.contDiffAt)

end Ray

variable [FiniteDimensional ℝ E]

/-- **B4.** Every C¹ map `f : E → E` mapping the closed unit ball into itself has a fixed point in the ball. -/
theorem exists_fixedPoint_of_contDiff {f : E → E} (hf : ContDiff ℝ 1 f)
    (hmaps : ∀ x : E, ‖x‖ ≤ 1 → ‖f x‖ ≤ 1) : ∃ x : E, ‖x‖ ≤ 1 ∧ f x = x := by
  by_contra hcon
  push Not at hcon
  have hcA : Continuous (rayA f) := ((contDiff_norm_sq ℝ).comp (contDiff_id.sub hf)).continuous
  have hcD : Continuous (rayDisc f) := by
    have hB : Continuous (rayB f) := (hf.inner ℝ (contDiff_id.sub hf)).continuous
    have hC : Continuous (rayC f) :=
      (((contDiff_norm_sq ℝ).comp hf).sub contDiff_const).continuous
    exact (hB.pow 2).sub (hcA.mul hC)
  set U : Set E := {x | 0 < rayA f x} ∩ {x | 0 < rayDisc f x} with hU_def
  have hU : IsOpen U := (isOpen_lt continuous_const hcA).inter (isOpen_lt continuous_const hcD)
  have hBU : closedBall (0 : E) 1 ⊆ U := fun x hx => by
    have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx
    exact ⟨rayA_pos (hcon x hx1), rayDisc_pos hx1 (hmaps x hx1) (hcon x hx1)⟩
  refine not_contDiffOn_retraction hU hBU (g := rayRet f)
    (fun x hx => (contDiffAt_rayRet hf hx.1 hx.2).contDiffWithinAt)
    (fun x hx => norm_rayRet hx.1 hx.2.le) (fun x hx => ?_)
  exact rayRet_of_norm_eq_one hx (hmaps x hx.le) (hcon x hx.le)

end ConformalDimension.Brouwer
