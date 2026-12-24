import ThickPoints.HbDefs
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# H1: the profile `t ↦ t^{-q} e^{-a/t}` and its radial version `x ↦ s^{-q} e^{-a/s}`, `s = 1 - |x|²`
-/

open MeasureTheory Polynomial PositiveQMetric

namespace ThickPoints.Hb

/-- `t^{-q} e^{-a/t}` for `t > 0`, `0` for `t ≤ 0` (`a > 0`). -/
noncomputable def prof (a : ℝ) (q : ℕ) (t : ℝ) : ℝ := t⁻¹ ^ q * expNegInvGlue (a⁻¹ * t)

lemma prof_nonneg {a : ℝ} (q : ℕ) {t : ℝ} (ha : 0 < a) : 0 ≤ prof a q t := by
  rcases le_or_gt t 0 with h | h
  · rw [prof, expNegInvGlue.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) h), mul_zero]
  · exact mul_nonneg (by positivity) (expNegInvGlue.nonneg _)

lemma prof_of_nonpos {a : ℝ} (q : ℕ) {t : ℝ} (ha : 0 < a) (h : t ≤ 0) : prof a q t = 0 := by
  rw [prof, expNegInvGlue.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) h), mul_zero]

lemma prof_pos {a : ℝ} (q : ℕ) {t : ℝ} (ha : 0 < a) (h : 0 < t) : 0 < prof a q t :=
  mul_pos (by positivity) (expNegInvGlue.pos_of_pos (by positivity))

/-- Products: the exponents add up, `e^{-a/t} e^{-a/t} = e^{-2a/t}`. -/
lemma prof_mul {a : ℝ} (ha : 0 < a) (p q : ℕ) (t : ℝ) : prof a p t * prof a q t = prof (2 * a) (p + q) t := by
  rcases le_or_gt t 0 with h | h
  · rw [prof_of_nonpos p ha h, prof_of_nonpos (p + q) (by positivity : 0 < 2 * a) h, zero_mul]
  · have h1 : ¬ a⁻¹ * t ≤ 0 := not_le.2 (by positivity)
    have h2 : ¬ (2 * a)⁻¹ * t ≤ 0 := not_le.2 (by positivity)
    simp only [prof, expNegInvGlue, h1, h2, ite_false]
    rw [pow_add, mul_mul_mul_comm, ← Real.exp_add]
    congr 2
    field_simp
    ring

lemma prof_eq_poly {a : ℝ} (ha : 0 < a) (q : ℕ) (t : ℝ) :
    prof a q t = (C (a⁻¹ ^ q) * X ^ q : ℝ[X]).eval (a⁻¹ * t)⁻¹ * expNegInvGlue (a⁻¹ * t) := by
  simp only [prof, eval_mul, eval_C, eval_pow, eval_X]
  rw [← mul_pow, mul_inv, inv_inv, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

lemma prof_contDiff {a : ℝ} (ha : 0 < a) (q : ℕ) {n : ℕ∞} : ContDiff ℝ n (prof a q) := by
  have : prof a q = fun t => (C (a⁻¹ ^ q) * X ^ q : ℝ[X]).eval (a⁻¹ * t)⁻¹ * expNegInvGlue (a⁻¹ * t) :=
    funext (prof_eq_poly ha q)
  rw [this]
  exact (expNegInvGlue.contDiff_polynomial_eval_inv_mul _).comp (contDiff_const.mul contDiff_id)

/-- `(t^{-q} e^{-a/t})' = a t^{-q-2} e^{-a/t} - q t^{-q-1} e^{-a/t}`, for every real `t`. -/
lemma prof_hasDerivAt {a : ℝ} (ha : 0 < a) (q : ℕ) (t : ℝ) :
    HasDerivAt (prof a q) (a * prof a (q + 2) t - q * prof a (q + 1) t) t := by
  have h0 : prof a q = fun t => (C (a⁻¹ ^ q) * X ^ q : ℝ[X]).eval (a⁻¹ * t)⁻¹ * expNegInvGlue (a⁻¹ * t) :=
    funext (prof_eq_poly ha q)
  have h1 := (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (C (a⁻¹ ^ q) * X ^ q : ℝ[X]) (a⁻¹ * t)).comp t
    ((hasDerivAt_id t).const_mul a⁻¹)
  rw [h0]
  refine h1.congr_deriv ?_
  have hu : (a⁻¹ * t)⁻¹ = a * t⁻¹ := by rw [mul_inv, inv_inv]
  simp only [prof, eval_mul, eval_sub, eval_pow, eval_X, eval_C, derivative_C_mul, derivative_X_pow, hu]
  rcases q with _ | q
  · simp; field_simp
  · simp only [Nat.add_sub_cancel, mul_pow, inv_pow]
    push_cast
    field_simp
    ring

/-- For `t ≤ 1` the profile increases with the exponent. -/
lemma prof_mono {a : ℝ} (ha : 0 < a) {p q : ℕ} (hpq : p ≤ q) {t : ℝ} (ht : t ≤ 1) : prof a p t ≤ prof a q t := by
  rcases le_or_gt t 0 with h | h
  · rw [prof_of_nonpos _ ha h, prof_of_nonpos _ ha h]
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ((one_le_inv₀ h).2 ht) hpq) (expNegInvGlue.nonneg _)

/-- Arithmetic and geometric mean: `2q t^{-q-1} ≤ a t^{-q-2} + (q²/a) t^{-q}`. -/
lemma prof_young {a : ℝ} (ha : 0 < a) (q : ℕ) (t : ℝ) :
    2 * q * prof a (q + 1) t ≤ a * prof a (q + 2) t + q ^ 2 / a * prof a q t := by
  rcases le_or_gt t 0 with h | h
  · simp [prof_of_nonpos _ ha h]
  · have h1 : 0 ≤ prof a q t := prof_nonneg q ha
    have e1 : prof a (q + 1) t = t⁻¹ * prof a q t := by rw [prof, prof, pow_succ]; ring
    have e2 : prof a (q + 2) t = t⁻¹ ^ 2 * prof a q t := by rw [prof, prof, pow_add]; ring
    rw [e1, e2]
    have : 2 * q * t⁻¹ ≤ a * t⁻¹ ^ 2 + q ^ 2 / a := by
      have h2 : a * t⁻¹ ^ 2 + q ^ 2 / a - 2 * q * t⁻¹ = (a * t⁻¹ - q) ^ 2 / a := by field_simp; ring
      have h3 : 0 ≤ (a * t⁻¹ - q) ^ 2 / a := by positivity
      linarith
    nlinarith

/-! ### The radial functions -/

variable {d : ℕ}

/-- `x ↦ s^{-q} e^{-a/s}`, `s = 1 - |x|²`. -/
noncomputable def bump (a : ℝ) (q : ℕ) (x : Space d) : ℝ := prof a q (1 - ‖x‖ ^ 2)

lemma bump_nonneg {a : ℝ} (ha : 0 < a) (q : ℕ) (x : Space d) : 0 ≤ bump a q x := prof_nonneg q ha

lemma bump_mul {a : ℝ} (ha : 0 < a) (p q : ℕ) (x : Space d) : bump a p x * bump a q x = bump (2 * a) (p + q) x :=
  prof_mul ha p q _

lemma bump_eq_zero {a : ℝ} (ha : 0 < a) (q : ℕ) {x : Space d} (hx : 1 ≤ ‖x‖) : bump a q x = 0 :=
  prof_of_nonpos q ha (by nlinarith)

lemma bump_contDiff {a : ℝ} (ha : 0 < a) (q : ℕ) {n : ℕ∞} : ContDiff ℝ n (bump (d := d) a q) :=
  (prof_contDiff ha q).comp (contDiff_const.sub (contDiff_norm_sq ℝ))

lemma bump_continuous {a : ℝ} (ha : 0 < a) (q : ℕ) : Continuous (bump (d := d) a q) :=
  (bump_contDiff ha q (n := 0)).continuous

lemma bump_hasCompactSupport {a : ℝ} (ha : 0 < a) (q : ℕ) : HasCompactSupport (bump (d := d) a q) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Space d) 1) fun x hx => bump_eq_zero ha q ?_
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  exact hx.le

/-- The derivative of `s^{-q} e^{-a/s}` in the direction `e`. -/
lemma bump_hasFDerivAt {a : ℝ} (ha : 0 < a) (q : ℕ) (x : Space d) :
    HasFDerivAt (bump a q) ((a * bump a (q + 2) x - q * bump a (q + 1) x) • (-((2 : ℝ) • innerSL ℝ x))) x := by
  have h1 : HasFDerivAt (fun y : Space d => 1 - ‖y‖ ^ 2) (-((2 : ℝ) • innerSL ℝ x)) x :=
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.congr_fderiv (by ext; simp [two_mul])).const_sub 1
  exact (prof_hasDerivAt ha q (1 - ‖x‖ ^ 2)).comp_hasFDerivAt x h1

lemma bump_fderiv {a : ℝ} (ha : 0 < a) (q : ℕ) (x e : Space d) :
    fderiv ℝ (bump a q) x e = -2 * inner ℝ e x * (a * bump a (q + 2) x - q * bump a (q + 1) x) := by
  rw [(bump_hasFDerivAt ha q x).fderiv]
  simp [real_inner_comm]
  ring

end ThickPoints.Hb
