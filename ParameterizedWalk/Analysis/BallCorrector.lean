import ParameterizedWalk.Analysis.BallGreen
import ParameterizedWalk.Analysis.NewtonianKernel

/-!
# The corrector of the ball Green function: gradient and uniform bounds

For `B = B_R(q)`, the corrector `H(x,y) = F(b(x,y)²)` of `G_B = Γ - H` (`ballGreenCorrector`) has
`∇_x H(x,y) = 2F'(b²) ((x - y) - (m_y/R²)(x - q))`, `m_y = R² - ‖y - q‖²` (`ballCorrectorGrad`,
`hasFDerivAt_ballGreenCorrector`).  Uniform bounds for `x ∈ B̄_r(q)`, `r < R`, `y ∈ B`:
`b(x,y)² ≥ (R - r)²` (`sq_sub_le_ballReflectionSq`, from `b ≥ R - |x - q||y - q|/R`),
`‖∇_x H‖ ≤ 6R|F'((R-r)²)|`, `|H| ≤ |F((R-r)²)| + |F(5R²)|`, and the Lipschitz bound
`‖∇_x H(x,y) - ∇_x H(x',y)‖ ≤ (2|F'((R-r)²)| + 36R² F''((R-r)²)) ‖x - x'‖` (`ballCorrectorGrad_lipschitz`),
via the Kelvin form `∇_x H(·,y) = quadGrad (‖y-q‖²/R²) y* 0` and `norm_fderiv_quadGrad_le`.
These feed Paper Prop 9.7(b): the harmonic part `p = ∫ H(·,y) f(y) dy` of a Green potential is `C^{1,1}_loc`.
-/

open MeasureTheory Metric Filter Set Function
open scoped InnerProductSpace Topology ContDiff NNReal
open InnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- `∇_x H_B(x,y) = 2F'(b(x,y)²) ((x - y) - ((R² - ‖y - q‖²)/R²)(x - q))`. -/
noncomputable def ballCorrectorGrad (d : ℕ) (q : Euc d) (R : ℝ) (x y : Euc d) : Euc d :=
  (2 * newtonProfileDeriv d (ballReflectionSq q R x y)) •
    ((x - y) - ((R ^ 2 - ‖y - q‖ ^ 2) / R ^ 2) • (x - q))

theorem hasFDerivAt_ballReflectionSq (q : Euc d) (R : ℝ) (x y : Euc d) :
    HasFDerivAt (fun x => ballReflectionSq q R x y)
      (innerSL ℝ ((2 : ℝ) • ((x - y) - ((R ^ 2 - ‖y - q‖ ^ 2) / R ^ 2) • (x - q)))) x := by
  have h1 := HasFDerivAt.norm_sq ((hasFDerivAt_id x).sub_const y)
  have h2 := HasFDerivAt.norm_sq ((hasFDerivAt_id x).sub_const q)
  have h3 := HasFDerivAt.mul_const (HasFDerivAt.const_sub h2 (R ^ 2))
    ((R ^ 2 - ‖y - q‖ ^ 2) / R ^ 2)
  have h4 := HasFDerivAt.add h1 h3
  have hfun : (fun x => ballReflectionSq q R x y) = fun x : Euc d =>
      ‖id x - y‖ ^ 2 + (R ^ 2 - ‖id x - q‖ ^ 2) * ((R ^ 2 - ‖y - q‖ ^ 2) / R ^ 2) := by
    funext x; simp only [ballReflectionSq, id]; ring
  rw [hfun]
  refine h4.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp [smul_eq_mul]
  ring

/-- The corrector is differentiable in `x` where `b(x,y)² > 0`, with gradient `ballCorrectorGrad`. -/
theorem hasFDerivAt_ballGreenCorrector (hd : 2 ≤ d) (q : Euc d) (R : ℝ) {x y : Euc d}
    (hs : 0 < ballReflectionSq q R x y) :
    HasFDerivAt (fun x => ballGreenCorrector d q R x y) (innerSL ℝ (ballCorrectorGrad d q R x y)) x := by
  have := (hasDerivAt_newtonProfile hd hs).comp_hasFDerivAt x (hasFDerivAt_ballReflectionSq q R x y)
  refine this.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp [ballCorrectorGrad, smul_eq_mul]
  ring

/-- `b(x,y)² ≥ (R - ‖x - q‖‖y - q‖/R)²` (Paper Lemma 9.4, proof). -/
theorem sq_le_ballReflectionSq {q x y : Euc d} {R : ℝ} (hR : 0 < R) :
    (R - ‖x - q‖ * ‖y - q‖ / R) ^ 2 ≤ ballReflectionSq q R x y := by
  unfold ballReflectionSq
  have htri : |‖x - q‖ - ‖y - q‖| ≤ ‖x - y‖ := by
    have := abs_norm_sub_norm_le (x - q) (y - q)
    rwa [sub_sub_sub_cancel_right] at this
  have hsq : (‖x - q‖ - ‖y - q‖) ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) htri 2
  have key : (R - ‖x - q‖ * ‖y - q‖ / R) ^ 2 =
      (‖x - q‖ - ‖y - q‖) ^ 2 + (R ^ 2 - ‖x - q‖ ^ 2) * (R ^ 2 - ‖y - q‖ ^ 2) / R ^ 2 := by
    field_simp; ring
  rw [key]; linarith

/-- Uniform lower bound: `b(x,y)² ≥ (R - r)²` for `‖x - q‖ ≤ r ≤ R` and `y ∈ B̄_R(q)`. -/
theorem sq_sub_le_ballReflectionSq {q x y : Euc d} {R r : ℝ} (hR : 0 < R) (hrR : r ≤ R)
    (hx : x ∈ closedBall q r) (hy : y ∈ closedBall q R) :
    (R - r) ^ 2 ≤ ballReflectionSq q R x y := by
  rw [mem_closedBall, dist_eq_norm] at hx hy
  refine le_trans ?_ (sq_le_ballReflectionSq hR)
  have h1 : ‖x - q‖ * ‖y - q‖ / R ≤ r := by
    rw [div_le_iff₀ hR]
    calc ‖x - q‖ * ‖y - q‖ ≤ r * R := mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)
      _ = r * R := rfl
  have h0 : 0 ≤ R - r := by linarith
  exact pow_le_pow_left₀ h0 (by linarith) 2

theorem ballReflectionSq_le {q x y : Euc d} {R : ℝ} (hR : 0 < R) (hx : x ∈ closedBall q R)
    (hy : y ∈ closedBall q R) : ballReflectionSq q R x y ≤ 5 * R ^ 2 := by
  rw [mem_closedBall, dist_eq_norm] at hx hy
  unfold ballReflectionSq
  have hxy : ‖x - y‖ ≤ 2 * R := by
    calc ‖x - y‖ = ‖(x - q) - (y - q)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖x - q‖ + ‖y - q‖ := norm_sub_le _ _
      _ ≤ 2 * R := by linarith
  have h1 : (R ^ 2 - ‖x - q‖ ^ 2) * (R ^ 2 - ‖y - q‖ ^ 2) / R ^ 2 ≤ R ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have a1 : 0 ≤ R ^ 2 - ‖x - q‖ ^ 2 := by nlinarith [norm_nonneg (x - q)]
    have a2 : R ^ 2 - ‖x - q‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (x - q)]
    have a3 : 0 ≤ R ^ 2 - ‖y - q‖ ^ 2 := by nlinarith [norm_nonneg (y - q)]
    have a4 : R ^ 2 - ‖y - q‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (y - q)]
    nlinarith [mul_le_mul a2 a4 a3 (by positivity)]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hxy 2]

/-- The vector part of `∇_x H` is bounded: `‖(x - y) - (m_y/R²)(x - q)‖ ≤ 3R` on `B̄ × B̄`. -/
theorem norm_ballCorrectorVec_le {q x y : Euc d} {R : ℝ} (hR : 0 < R) (hx : x ∈ closedBall q R)
    (hy : y ∈ closedBall q R) :
    ‖(x - y) - ((R ^ 2 - ‖y - q‖ ^ 2) / R ^ 2) • (x - q)‖ ≤ 3 * R := by
  rw [mem_closedBall, dist_eq_norm] at hx hy
  have hm0 : 0 ≤ (R ^ 2 - ‖y - q‖ ^ 2) / R ^ 2 := by
    have : 0 ≤ R ^ 2 - ‖y - q‖ ^ 2 := by nlinarith [norm_nonneg (y - q)]
    positivity
  have hm1 : (R ^ 2 - ‖y - q‖ ^ 2) / R ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [norm_nonneg (y - q)]
  calc ‖(x - y) - ((R ^ 2 - ‖y - q‖ ^ 2) / R ^ 2) • (x - q)‖
      ≤ ‖x - y‖ + ‖((R ^ 2 - ‖y - q‖ ^ 2) / R ^ 2) • (x - q)‖ := norm_sub_le _ _
    _ ≤ (‖x - q‖ + ‖y - q‖) + 1 * ‖x - q‖ := by
        gcongr
        · calc ‖x - y‖ = ‖(x - q) - (y - q)‖ := by rw [sub_sub_sub_cancel_right]
            _ ≤ ‖x - q‖ + ‖y - q‖ := norm_sub_le _ _
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hm0]
          exact mul_le_mul_of_nonneg_right hm1 (norm_nonneg _)
    _ ≤ 3 * R := by linarith

/-- `|F'|` is nonincreasing on `(0, ∞)`. -/
theorem abs_newtonProfileDeriv_anti (hd : 1 ≤ d) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    |newtonProfileDeriv d t| ≤ |newtonProfileDeriv d s| := by
  have hσ := unitSphereArea_pos hd
  have ht : 0 < t := lt_of_lt_of_le hs hst
  unfold newtonProfileDeriv
  rw [abs_div, abs_div, abs_neg, abs_neg, abs_of_pos (Real.rpow_pos_of_pos ht _),
    abs_of_pos (Real.rpow_pos_of_pos hs _)]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
  exact Real.rpow_le_rpow_of_nonpos hs hst (by
    have : (0 : ℝ) ≤ d := by positivity
    linarith)

/-- `F''` is nonincreasing on `(0, ∞)`. -/
theorem newtonProfileDeriv2_anti (hd : 1 ≤ d) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    newtonProfileDeriv2 d t ≤ newtonProfileDeriv2 d s := by
  have hσ := unitSphereArea_pos hd
  unfold newtonProfileDeriv2
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
  exact Real.rpow_le_rpow_of_nonpos hs hst (by
    have : (0 : ℝ) ≤ d := by positivity
    linarith)

theorem norm_ballCorrectorGrad_le (hd : 1 ≤ d) {q x y : Euc d} {R r : ℝ} (hR : 0 < R) (hrR : r < R)
    (hx : x ∈ closedBall q r) (hy : y ∈ closedBall q R) :
    ‖ballCorrectorGrad d q R x y‖ ≤ 2 * |newtonProfileDeriv d ((R - r) ^ 2)| * (3 * R) := by
  have hxR : x ∈ closedBall q R := closedBall_subset_closedBall hrR.le hx
  have hκ : 0 < (R - r) ^ 2 := by have : 0 < R - r := by linarith
                                  positivity
  have hF := abs_newtonProfileDeriv_anti hd hκ (sq_sub_le_ballReflectionSq hR hrR.le hx hy)
  have hv := norm_ballCorrectorVec_le hR hxR hy
  calc ‖ballCorrectorGrad d q R x y‖
      = 2 * |newtonProfileDeriv d (ballReflectionSq q R x y)| *
        ‖(x - y) - ((R ^ 2 - ‖y - q‖ ^ 2) / R ^ 2) • (x - q)‖ := by
        rw [ballCorrectorGrad, norm_smul, Real.norm_eq_abs, abs_mul]; norm_num
    _ ≤ 2 * |newtonProfileDeriv d ((R - r) ^ 2)| * (3 * R) := by gcongr

theorem abs_ballGreenCorrector_le (hd : 2 ≤ d) {q x y : Euc d} {R r : ℝ} (hR : 0 < R) (hrR : r < R)
    (hx : x ∈ closedBall q r) (hy : y ∈ closedBall q R) :
    |ballGreenCorrector d q R x y| ≤ |newtonProfile d ((R - r) ^ 2)| + |newtonProfile d (5 * R ^ 2)| := by
  have hxR : x ∈ closedBall q R := closedBall_subset_closedBall hrR.le hx
  have hκ : 0 < (R - r) ^ 2 := by have : 0 < R - r := by linarith
                                  positivity
  have h1 := sq_sub_le_ballReflectionSq hR hrR.le hx hy
  have h2 := ballReflectionSq_le hR hxR hy
  have hs : 0 < ballReflectionSq q R x y := lt_of_lt_of_le hκ h1
  have hT : 0 < 5 * R ^ 2 := by positivity
  have a1 := (strictAntiOn_newtonProfile hd).antitoneOn hκ hs h1
  have a2 := (strictAntiOn_newtonProfile hd).antitoneOn hs hT h2
  unfold ballGreenCorrector
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (newtonProfile d (5 * R ^ 2)), abs_nonneg (newtonProfile d ((R - r) ^ 2))]
  · linarith [le_abs_self (newtonProfile d ((R - r) ^ 2)), abs_nonneg (newtonProfile d (5 * R ^ 2))]

/-- The vector part of the corrector gradient in Kelvin form:
`(x - y) - (m_y/R²)(x - q) = (‖y - q‖²/R²)(x - y*)` for `y ≠ q`. -/
theorem ballCorrectorVec_eq_kelvin {q y : Euc d} {R : ℝ} (hR : R ≠ 0) (hy : y ≠ q) (x : Euc d) :
    (x - y) - ((R ^ 2 - ‖y - q‖ ^ 2) / R ^ 2) • (x - q) =
      (‖y - q‖ ^ 2 / R ^ 2) • (x - kelvinReflection q R y) := by
  have hb : ‖y - q‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hy)
  unfold kelvinReflection
  have e1 : x - y = (x - q) - (y - q) := by abel
  have e2 : x - (q + (R ^ 2 / ‖y - q‖ ^ 2) • (y - q)) =
      (x - q) - (R ^ 2 / ‖y - q‖ ^ 2) • (y - q) := by abel
  have hc : ‖y - q‖ ^ 2 / R ^ 2 * (R ^ 2 / ‖y - q‖ ^ 2) = 1 := by field_simp
  have hm : (R ^ 2 - ‖y - q‖ ^ 2) / R ^ 2 = 1 - ‖y - q‖ ^ 2 / R ^ 2 := by field_simp
  rw [e1, e2, smul_sub (‖y - q‖ ^ 2 / R ^ 2) (x - q), smul_smul, hc, one_smul, hm]
  module

/-- The Kelvin form of the corrector gradient: `∇_x H(·,y) = quadGrad (‖y-q‖²/R²) y* 0` for `y ≠ q`. -/
theorem ballCorrectorGrad_eq_quadGrad {q y : Euc d} {R : ℝ} (hR : R ≠ 0) (hy : y ≠ q) (x : Euc d) :
    ballCorrectorGrad d q R x y =
      quadGrad d (‖y - q‖ ^ 2 / R ^ 2) (kelvinReflection q R y) 0 x := by
  unfold ballCorrectorGrad quadGrad
  rw [add_zero, ← ballReflectionSq_eq_kelvin hR hy x, ballCorrectorVec_eq_kelvin hR hy x, smul_smul]
  ring_nf

theorem ballCorrectorGrad_center (q : Euc d) {R : ℝ} (hR : R ≠ 0) (x : Euc d) :
    ballCorrectorGrad d q R x q = 0 := by
  unfold ballCorrectorGrad
  have : (R ^ 2 - ‖q - q‖ ^ 2) / R ^ 2 = 1 := by
    rw [sub_self, norm_zero]; field_simp; ring
  rw [this, one_smul, sub_sub_sub_cancel_left, sub_self, smul_zero]

/-- **Lipschitz bound** of `x ↦ ∇_x H(x,y)` on `B̄_r(q)`, `r < R`, uniformly in `y ∈ B_R(q)`. -/
theorem ballCorrectorGrad_lipschitz (hd : 2 ≤ d) {q y : Euc d} {R r : ℝ} (hR : 0 < R) (hrR : r < R)
    (hy : y ∈ ball q R) {x x' : Euc d} (hx : x ∈ closedBall q r) (hx' : x' ∈ closedBall q r) :
    ‖ballCorrectorGrad d q R x y - ballCorrectorGrad d q R x' y‖ ≤
      (2 * |newtonProfileDeriv d ((R - r) ^ 2)| + 36 * R ^ 2 * newtonProfileDeriv2 d ((R - r) ^ 2)) *
        ‖x - x'‖ := by
  have hd1 : 1 ≤ d := by omega
  have hκ : 0 < (R - r) ^ 2 := by have : 0 < R - r := by linarith
                                  positivity
  have hC : 0 ≤ 2 * |newtonProfileDeriv d ((R - r) ^ 2)| +
      36 * R ^ 2 * newtonProfileDeriv2 d ((R - r) ^ 2) := by
    have := newtonProfileDeriv2_pos hd1 hκ
    positivity
  by_cases hyq : y = q
  · subst hyq
    rw [ballCorrectorGrad_center y hR.ne', ballCorrectorGrad_center y hR.ne', sub_self, norm_zero]
    exact mul_nonneg hC (norm_nonneg _)
  set c := ‖y - q‖ ^ 2 / R ^ 2
  set p := kelvinReflection q R y
  have hyc : y ∈ closedBall q R := ball_subset_closedBall hy
  have hc1 : c ≤ 1 := by
    rw [mem_ball, dist_eq_norm] at hy
    simp only [c]
    rw [div_le_one (by positivity)]
    nlinarith [norm_nonneg (y - q)]
  have hc0 : 0 ≤ c := by positivity
  have hs : ∀ ξ ∈ closedBall q r, (R - r) ^ 2 ≤ c * ‖ξ - p‖ ^ 2 + 0 := by
    intro ξ hξ
    rw [add_zero, ← ballReflectionSq_eq_kelvin hR.ne' hyq ξ]
    exact sq_sub_le_ballReflectionSq hR hrR.le hξ hyc
  rw [ballCorrectorGrad_eq_quadGrad hR.ne' hyq, ballCorrectorGrad_eq_quadGrad hR.ne' hyq]
  refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (s := closedBall q r)
    (fun ξ hξ => (hasFDerivAt_quadGrad c 0 p (lt_of_lt_of_le hκ (hs ξ hξ))).hasFDerivWithinAt)
    (fun ξ hξ => ?_) (convex_closedBall _ _) hx' hx
  refine (norm_fderiv_quadGrad_le c 0 p ξ).trans ?_
  have hsξ := hs ξ hξ
  have hpos : 0 < c * ‖ξ - p‖ ^ 2 + 0 := lt_of_lt_of_le hκ hsξ
  have h1 : |2 * c * newtonProfileDeriv d (c * ‖ξ - p‖ ^ 2 + 0)| ≤
      2 * |newtonProfileDeriv d ((R - r) ^ 2)| := by
    rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_of_nonneg hc0, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc c * |newtonProfileDeriv d (c * ‖ξ - p‖ ^ 2 + 0)|
        ≤ 1 * |newtonProfileDeriv d (c * ‖ξ - p‖ ^ 2 + 0)| :=
          mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)
      _ ≤ |newtonProfileDeriv d ((R - r) ^ 2)| := by
          rw [one_mul]; exact abs_newtonProfileDeriv_anti hd1 hκ hsξ
  have hξR : ξ ∈ closedBall q R := closedBall_subset_closedBall hrR.le hξ
  have hvec : ‖c • (ξ - p)‖ ≤ 3 * R := by
    rw [← ballCorrectorVec_eq_kelvin hR.ne' hyq ξ]
    exact norm_ballCorrectorVec_le hR hξR hyc
  have h2 : 4 * c ^ 2 * |newtonProfileDeriv2 d (c * ‖ξ - p‖ ^ 2 + 0)| * ‖ξ - p‖ ^ 2 ≤
      36 * R ^ 2 * newtonProfileDeriv2 d ((R - r) ^ 2) := by
    rw [abs_of_pos (newtonProfileDeriv2_pos hd1 hpos)]
    have hF := newtonProfileDeriv2_anti hd1 hκ hsξ
    have hF0 := (newtonProfileDeriv2_pos hd1 hpos).le
    have hv2 : c ^ 2 * ‖ξ - p‖ ^ 2 ≤ 9 * R ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0] at hvec
      have := pow_le_pow_left₀ (by positivity) hvec 2
      nlinarith
    calc 4 * c ^ 2 * newtonProfileDeriv2 d (c * ‖ξ - p‖ ^ 2 + 0) * ‖ξ - p‖ ^ 2
        = 4 * (c ^ 2 * ‖ξ - p‖ ^ 2) * newtonProfileDeriv2 d (c * ‖ξ - p‖ ^ 2 + 0) := by ring
      _ ≤ 4 * (9 * R ^ 2) * newtonProfileDeriv2 d ((R - r) ^ 2) := by
          gcongr
      _ = 36 * R ^ 2 * newtonProfileDeriv2 d ((R - r) ^ 2) := by ring
  linarith

end ParameterizedWalk
