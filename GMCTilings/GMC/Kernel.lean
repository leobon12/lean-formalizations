import GMCTilings.GMC.Cov

/-!
# The logarithmic kernel against test functions (the analysis behind T3 Lemma 4.0)

For a mean-zero test function `η` with `|η| ≤ A`, supported in `B(y, R)`:

* (S) `|Pη(u)| ≤ c A R^{d+1} / (|u-y| + R)`, where `Pη(u) = ∫ -log|u-v| η(v) dv` (`abs_markovLogPot_le`);
* (D) `|B(φ, η)| ≤ c A₁ A₂ R^{2d+2} / (|x-y| + R)²` for two such functions (`abs_logCovRd_le`).

Both are proved from two elementary inequalities for `log|·|` (`abs_log_norm_add_sub_le`, `abs_log_norm_second_diff_le`) and from the local integrability of
`log|·|`, with no derivative of the mollifier in `δ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal RealInnerProductSpace

namespace GMCTilings

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ### Two inequalities for the logarithm -/

theorem abs_log_sub_log_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : |Real.log a - Real.log b| ≤ |a - b| / min a b := by
  have hm : 0 < min a b := lt_min ha hb
  rw [abs_le]
  have h1 : Real.log a - Real.log b ≤ (a - b) / b := by
    rw [← Real.log_div ha.ne' hb.ne']
    have := Real.log_le_sub_one_of_pos (div_pos ha hb)
    have e : a / b - 1 = (a - b) / b := by field_simp
    linarith
  have h2 : Real.log b - Real.log a ≤ (b - a) / a := by
    rw [← Real.log_div hb.ne' ha.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hb ha)
    have e : b / a - 1 = (b - a) / a := by field_simp
    linarith
  have h3 : (a - b) / b ≤ |a - b| / min a b := by
    refine div_le_div₀ (abs_nonneg _) (le_abs_self _) hm (min_le_right _ _)
  have h4 : (b - a) / a ≤ |a - b| / min a b := by
    refine div_le_div₀ (abs_nonneg _) ?_ hm (min_le_left _ _)
    rw [abs_sub_comm]
    exact le_abs_self _
  constructor <;> linarith

/-- `|log|x+p| - log|x|| ≤ 2|p|/|x|` for `|p| ≤ |x|/2`. -/
theorem abs_log_norm_add_sub_le {E : Type*} [NormedAddCommGroup E] {x p : E} (hx : x ≠ 0) (hp : ‖p‖ ≤ ‖x‖ / 2) :
    |Real.log ‖x + p‖ - Real.log ‖x‖| ≤ 2 * ‖p‖ / ‖x‖ := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 : ‖x‖ / 2 ≤ ‖x + p‖ := by
    have := norm_sub_norm_le x (-p)
    rw [norm_neg, sub_neg_eq_add] at this
    linarith
  have h2 : 0 < ‖x + p‖ := by linarith
  refine (abs_log_sub_log_le h2 hx0).trans ?_
  have h3 : |‖x + p‖ - ‖x‖| ≤ ‖p‖ := by
    have := abs_norm_sub_norm_le (x + p) x
    simpa using this
  have h4 : ‖x‖ / 2 ≤ min ‖x + p‖ ‖x‖ := le_min h1 (by linarith)
  calc |‖x + p‖ - ‖x‖| / min ‖x + p‖ ‖x‖ ≤ ‖p‖ / (‖x‖ / 2) :=
        div_le_div₀ (norm_nonneg _) h3 (by positivity) h4
    _ = 2 * ‖p‖ / ‖x‖ := by field_simp

theorem abs_log_one_add_le {ξ : ℝ} (hξ : |ξ| ≤ 1 / 2) : |Real.log (1 + ξ)| ≤ 2 * |ξ| := by
  have h0 := abs_le.1 hξ
  have hpos : 0 < 1 + ξ := by linarith [h0.1]
  rw [abs_le]
  have h1 : Real.log (1 + ξ) ≤ ξ := by
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have h2 : -Real.log (1 + ξ) ≤ 2 * |ξ| := by
    rw [← Real.log_inv]
    have := Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
    have e : (1 + ξ)⁻¹ - 1 = -ξ / (1 + ξ) := by field_simp; ring
    have h3 : -ξ / (1 + ξ) ≤ 2 * |ξ| := by
      rw [div_le_iff₀ hpos]
      have h4 : -ξ ≤ |ξ| := neg_le_abs ξ
      have h5 : 0 ≤ |ξ| := abs_nonneg _
      nlinarith [h0.1]
    linarith
  have h6 := le_abs_self ξ
  have h7 := abs_nonneg ξ
  constructor <;> linarith

/-- The second difference of `log|·|`: `|log|x+p+q| - log|x+p| - log|x+q| + log|x|| ≤ 13 |p||q|/|x|²` for `|p|, |q| ≤ |x|/8`. -/
theorem abs_log_norm_second_diff_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x p q : E} (hx : x ≠ 0)
    (hp : ‖p‖ ≤ ‖x‖ / 8) (hq : ‖q‖ ≤ ‖x‖ / 8) :
    |Real.log ‖x + p + q‖ - Real.log ‖x + p‖ - Real.log ‖x + q‖ + Real.log ‖x‖| ≤ 13 * (‖p‖ * ‖q‖) / ‖x‖ ^ 2 := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  set r := ‖x‖ with hr
  set a := ‖p‖ with ha
  set b := ‖q‖ with hb
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  -- squared norms
  set X := r ^ 2 with hX
  set P := 2 * ⟪x, p⟫ + a ^ 2 with hP
  set R := 2 * ⟪x, q⟫ + b ^ 2 with hR
  have eB : ‖x + p‖ ^ 2 = X + P := by rw [norm_add_sq_real]; ring
  have eC : ‖x + q‖ ^ 2 = X + R := by rw [norm_add_sq_real]; ring
  have eA : ‖x + p + q‖ ^ 2 = X + P + R + 2 * ⟪p, q⟫ := by
    rw [norm_add_sq_real, eB, inner_add_left]; ring
  have hxp : |⟪x, p⟫| ≤ r * a := abs_real_inner_le_norm x p
  have hxq : |⟪x, q⟫| ≤ r * b := abs_real_inner_le_norm x q
  have hpq : |⟪p, q⟫| ≤ a * b := abs_real_inner_le_norm p q
  have ha8 : a ≤ r / 8 := hp
  have hb8 : b ≤ r / 8 := hq
  have hXpos : 0 < X := by positivity
  have hPabs : |P| ≤ (17 / 8) * (r * a) := by
    have h1 : |P| ≤ 2 * |⟪x, p⟫| + a ^ 2 := by
      rw [hP]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (by positivity : 0 ≤ a ^ 2)]
    have h2 : a ^ 2 ≤ (1 / 8) * (r * a) := by
      have := mul_le_mul_of_nonneg_right ha8 ha0
      calc a ^ 2 = a * a := by ring
        _ ≤ r / 8 * a := this
        _ = _ := by ring
    have h3 : 2 * |⟪x, p⟫| ≤ 2 * (r * a) := by linarith
    calc |P| ≤ 2 * |⟪x, p⟫| + a ^ 2 := h1
      _ ≤ 2 * (r * a) + (1 / 8) * (r * a) := add_le_add h3 h2
      _ = _ := by ring
  have hRabs : |R| ≤ (17 / 8) * (r * b) := by
    have h1 : |R| ≤ 2 * |⟪x, q⟫| + b ^ 2 := by
      rw [hR]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (by positivity : 0 ≤ b ^ 2)]
    have h2 : b ^ 2 ≤ (1 / 8) * (r * b) := by
      have := mul_le_mul_of_nonneg_right hb8 hb0
      calc b ^ 2 = b * b := by ring
        _ ≤ r / 8 * b := this
        _ = _ := by ring
    have h3 : 2 * |⟪x, q⟫| ≤ 2 * (r * b) := by linarith
    calc |R| ≤ 2 * |⟪x, q⟫| + b ^ 2 := h1
      _ ≤ 2 * (r * b) + (1 / 8) * (r * b) := add_le_add h3 h2
      _ = _ := by ring
  -- lower bounds for the denominators
  have hBlow : (49 / 64) * X ≤ X + P := by
    have h1 : (7 / 8) * r ≤ ‖x + p‖ := by
      have := norm_sub_norm_le x (-p)
      rw [norm_neg, sub_neg_eq_add] at this
      linarith
    rw [← eB, hX]
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    calc (49 / 64) * r ^ 2 = ((7 / 8) * r) ^ 2 := by ring
      _ ≤ _ := h2
  have hClow : (49 / 64) * X ≤ X + R := by
    have h1 : (7 / 8) * r ≤ ‖x + q‖ := by
      have := norm_sub_norm_le x (-q)
      rw [norm_neg, sub_neg_eq_add] at this
      linarith
    rw [← eC, hX]
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    calc (49 / 64) * r ^ 2 = ((7 / 8) * r) ^ 2 := by ring
      _ ≤ _ := h2
  have h49 : 0 < (49 / 64) * X := by positivity
  have hBpos : 0 < X + P := lt_of_lt_of_le h49 hBlow
  have hCpos : 0 < X + R := lt_of_lt_of_le h49 hClow
  set N := 2 * X * ⟪p, q⟫ - P * R with hN
  have hBC : (X + P) * (X + R) * (1 + N / ((X + P) * (X + R))) = (X + P + R + 2 * ⟪p, q⟫) * X := by
    have hne : (X + P) * (X + R) ≠ 0 := (mul_pos hBpos hCpos).ne'
    rw [mul_add, mul_one, mul_div_cancel₀ _ hne, hN]
    ring
  have hNabs : |N| ≤ 7 * X * (a * b) := by
    have h1 : |N| ≤ 2 * X * |⟪p, q⟫| + |P| * |R| := by
      rw [hN, sub_eq_add_neg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hXpos]
    have h2 : |P| * |R| ≤ ((17 / 8) * (r * a)) * ((17 / 8) * (r * b)) :=
      mul_le_mul hPabs hRabs (abs_nonneg _) (by positivity)
    have h3 : 2 * X * |⟪p, q⟫| ≤ 2 * X * (a * b) := mul_le_mul_of_nonneg_left hpq (by positivity)
    have h4 : ((17 / 8) * (r * a)) * ((17 / 8) * (r * b)) = (289 / 64) * (X * (a * b)) := by rw [hX]; ring
    have h5 : 0 ≤ X * (a * b) := by positivity
    calc |N| ≤ 2 * X * |⟪p, q⟫| + |P| * |R| := h1
      _ ≤ 2 * X * (a * b) + (289 / 64) * (X * (a * b)) := add_le_add h3 (h2.trans_eq h4)
      _ ≤ 7 * X * (a * b) := by
        have e1 : 2 * X * (a * b) = 2 * (X * (a * b)) := by ring
        have e2 : 7 * X * (a * b) = 7 * (X * (a * b)) := by ring
        rw [e1, e2]
        linarith
  have hdenlow : (2401 / 4096) * X ^ 2 ≤ (X + P) * (X + R) := by
    have := mul_le_mul hBlow hClow h49.le hBpos.le
    calc (2401 / 4096) * X ^ 2 = (49 / 64) * X * ((49 / 64) * X) := by ring
      _ ≤ _ := this
  set ξ := N / ((X + P) * (X + R)) with hξ
  have hξabs : |ξ| ≤ 13 * (a * b) / X := by
    rw [hξ, abs_div, abs_of_pos (mul_pos hBpos hCpos), div_le_div_iff₀ (mul_pos hBpos hCpos) hXpos]
    have h1 : |N| * X ≤ 7 * X * (a * b) * X := mul_le_mul_of_nonneg_right hNabs hXpos.le
    have h2 : 7 * X * (a * b) * X ≤ 13 * (a * b) * ((X + P) * (X + R)) := by
      have h3 : 13 * (a * b) * ((2401 / 4096) * X ^ 2) ≤ 13 * (a * b) * ((X + P) * (X + R)) :=
        mul_le_mul_of_nonneg_left hdenlow (by positivity)
      have h4 : 0 ≤ (a * b) * X ^ 2 := by positivity
      have e1 : 7 * X * (a * b) * X = 7 * ((a * b) * X ^ 2) := by ring
      have e2 : 13 * (a * b) * ((2401 / 4096) * X ^ 2) = (13 * 2401 / 4096) * ((a * b) * X ^ 2) := by ring
      rw [e1]
      rw [e2] at h3
      refine le_trans ?_ h3
      have h5 : (7 : ℝ) ≤ 13 * 2401 / 4096 := by norm_num
      exact mul_le_mul_of_nonneg_right h5 h4
    exact h1.trans h2
  have hξsmall : |ξ| ≤ 1 / 2 := by
    refine hξabs.trans ?_
    rw [div_le_iff₀ hXpos, hX]
    have h1 : a * b ≤ (r / 8) * (r / 8) := mul_le_mul ha8 hb8 hb0 (by positivity)
    have e : (r / 8) * (r / 8) = r ^ 2 / 64 := by ring
    rw [e] at h1
    have h2 : 0 ≤ r ^ 2 := by positivity
    linarith
  -- the logarithms
  have hlog : ∀ v : E, v ≠ 0 → Real.log ‖v‖ = Real.log (‖v‖ ^ 2) / 2 := by
    intro v _
    rw [Real.log_pow]
    push_cast
    ring
  have hxp0 : x + p ≠ 0 := by
    intro h
    have : ‖x + p‖ ^ 2 = 0 := by rw [h]; simp
    rw [eB] at this
    linarith
  have hxq0 : x + q ≠ 0 := by
    intro h
    have : ‖x + q‖ ^ 2 = 0 := by rw [h]; simp
    rw [eC] at this
    linarith
  have hApos : 0 < X + P + R + 2 * ⟪p, q⟫ := by
    have hne : (X + P) * (X + R) * (1 + ξ) > 0 := by
      have h0 := abs_le.1 hξsmall
      have : 0 < 1 + ξ := by linarith [h0.1]
      exact mul_pos (mul_pos hBpos hCpos) this
    rw [hBC] at hne
    exact (mul_pos_iff_of_pos_right hXpos).1 hne
  have hxpq0 : x + p + q ≠ 0 := by
    intro h
    have : ‖x + p + q‖ ^ 2 = 0 := by rw [h]; simp
    rw [eA] at this
    linarith
  rw [hlog _ hxpq0, hlog _ hxp0, hlog _ hxq0, hlog x hx, eA, eB, eC]
  have hlogeq : Real.log (X + P + R + 2 * ⟪p, q⟫) + Real.log X - Real.log (X + P) - Real.log (X + R) =
      Real.log (1 + ξ) := by
    have h1 : Real.log ((X + P + R + 2 * ⟪p, q⟫) * X) = Real.log ((X + P) * (X + R) * (1 + ξ)) := by rw [hBC]
    have h0 := abs_le.1 hξsmall
    have hpos1 : 0 < 1 + ξ := by linarith [h0.1]
    rw [Real.log_mul hApos.ne' hXpos.ne', Real.log_mul (mul_pos hBpos hCpos).ne' hpos1.ne',
      Real.log_mul hBpos.ne' hCpos.ne'] at h1
    linarith
  have e : Real.log (X + P + R + 2 * ⟪p, q⟫) / 2 - Real.log (X + P) / 2 - Real.log (X + R) / 2 + Real.log (r ^ 2) / 2 =
      Real.log (1 + ξ) / 2 := by
    rw [← hlogeq]
    ring
  rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h6 := abs_log_one_add_le hξsmall
  have h7 : 2 * |ξ| ≤ 2 * (13 * (a * b) / X) := by linarith
  calc |Real.log (1 + ξ)| / 2 ≤ 2 * (13 * (a * b) / X) / 2 := by
        apply div_le_div_of_nonneg_right (h6.trans h7) (by norm_num)
    _ = 13 * (a * b) / r ^ 2 := by rw [hX]; ring

/-! ### Integrability and the scaled mass of `log` -/

/-- `v ↦ ψ(v) (-log|u-v|)` is integrable. -/
theorem integrable_mul_log (hd : 1 ≤ d) (ψ : TestRd d) (u : Rd d) : Integrable fun v => -Real.log ‖u - v‖ * ψ v := by
  have h1 := ψ.hasCompactSupport.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (markov_locallyIntegrable_log_norm hd) ψ.continuous u
  have h2 := (Integrable.comp_sub_left h1 u).neg
  refine h2.congr (ae_of_all _ fun v => ?_)
  simp [neg_mul]

/-- The constant `∫_{B(0,17)} |log|x|| dx`. -/
noncomputable def cNear (d : ℕ) : ℝ := ∫ x in ball (0 : Rd d) 17, |Real.log ‖x‖|

theorem cNear_nonneg (d : ℕ) : 0 ≤ cNear d := integral_nonneg fun _ => abs_nonneg _

theorem integrableOn_abs_log (hd : 1 ≤ d) (R : ℝ) : IntegrableOn (fun x : Rd d => |Real.log ‖x‖|) (ball 0 R) := by
  have h := (markov_locallyIntegrable_log_norm hd).integrableOn_isCompact (isCompact_closedBall (0 : Rd d) R)
  exact (h.mono_set ball_subset_closedBall).abs

/-- The unit ball volume. -/
noncomputable def vd (d : ℕ) : ℝ := (volume (ball (0 : Rd d) 1)).toReal

theorem vd_nonneg (d : ℕ) : 0 ≤ vd d := ENNReal.toReal_nonneg

theorem volume_ball_toReal (y : Rd d) {R : ℝ} (hR : 0 < R) : (volume (ball y R)).toReal = R ^ d * vd d := by
  have := Measure.addHaar_ball_of_pos (volume : Measure (Rd d)) y hR
  rw [this, ENNReal.toReal_mul, finrank_rd, ENNReal.toReal_ofReal (by positivity)]
  rfl

/-- The dominating function of the scaled logarithm. -/
noncomputable def logDom (d : ℕ) : Rd d → ℝ := (ball (0 : Rd d) 17).indicator fun x => |Real.log ‖x‖|

theorem integrable_logDom (hd : 1 ≤ d) : Integrable (logDom d) :=
  (integrableOn_abs_log hd 17).integrable_indicator isOpen_ball.measurableSet

theorem logDom_nonneg (x : Rd d) : 0 ≤ logDom d x := indicator_nonneg (fun _ _ => abs_nonneg _) x

theorem integrable_logDom_comp (hd : 1 ≤ d) (u : Rd d) {R : ℝ} (hR : 0 < R) :
    Integrable fun v => logDom d (R⁻¹ • (u - v)) := by
  have h1 : Integrable fun w : Rd d => logDom d (R⁻¹ • w) := (integrable_logDom hd).comp_smul (inv_ne_zero hR.ne')
  exact h1.comp_sub_left u

theorem integral_logDom_comp (u : Rd d) {R : ℝ} (hR : 0 < R) : ∫ v, logDom d (R⁻¹ • (u - v)) = R ^ d * cNear d := by
  have h1 := integral_sub_left_eq_self (fun w : Rd d => logDom d (R⁻¹ • w)) (volume : Measure (Rd d)) u
  rw [h1, Measure.integral_comp_inv_smul_of_nonneg volume (logDom d) (hR := hR.le), finrank_rd, smul_eq_mul]
  congr 1
  exact integral_indicator isOpen_ball.measurableSet

/-- On `B(y, R)`, the scaled logarithm is the dominating function. -/
theorem abs_log_scaled_eq {y u v : Rd d} {R : ℝ} (hR : 0 < R) (hu : ‖u - y‖ ≤ 16 * R) (hv : v ∈ ball y R) :
    |Real.log (‖u - v‖ / R)| = logDom d (R⁻¹ • (u - v)) := by
  have hw : R⁻¹ • (u - v) ∈ ball (0 : Rd d) 17 := by
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_lt_iff₀ hR]
    have h3 : ‖v - y‖ < R := by rwa [mem_ball, dist_eq_norm] at hv
    have h4 : ‖u - v‖ ≤ ‖u - y‖ + ‖y - v‖ := norm_sub_le_norm_sub_add_norm_sub u y v
    rw [norm_sub_rev y v] at h4
    linarith
  simp only [logDom, indicator_of_mem hw, norm_smul, norm_inv, Real.norm_of_nonneg hR.le]
  rw [inv_mul_eq_div]

theorem integrableOn_abs_log_scaled (hd : 1 ≤ d) {y u : Rd d} {R : ℝ} (hR : 0 < R) (hu : ‖u - y‖ ≤ 16 * R) :
    IntegrableOn (fun v => |Real.log (‖u - v‖ / R)|) (ball y R) := by
  have h2 : IntegrableOn (fun v => logDom d (R⁻¹ • (u - v))) (ball y R) := (integrable_logDom_comp hd u hR).integrableOn
  exact h2.congr_fun (fun v hv => (abs_log_scaled_eq hR hu hv).symm) isOpen_ball.measurableSet

/-- The mass of `|log(|u-v|/R)|` over `B(y,R)`, for `|u - y| ≤ 16R`. -/
theorem integral_abs_log_scaled_le (hd : 1 ≤ d) {y u : Rd d} {R : ℝ} (hR : 0 < R) (hu : ‖u - y‖ ≤ 16 * R) :
    ∫ v in ball y R, |Real.log (‖u - v‖ / R)| ≤ R ^ d * cNear d := by
  rw [← integral_logDom_comp u hR]
  have hmono : ∫ v in ball y R, |Real.log (‖u - v‖ / R)| = ∫ v in ball y R, logDom d (R⁻¹ • (u - v)) :=
    setIntegral_congr_fun isOpen_ball.measurableSet fun v hv => abs_log_scaled_eq hR hu hv
  rw [hmono]
  exact setIntegral_le_integral (integrable_logDom_comp hd u hR) (ae_of_all _ fun v => logDom_nonneg _)

theorem ae_ne_point (hd : 1 ≤ d) (u : Rd d) : ∀ᵐ v : Rd d, v ≠ u := by
  have : Nontrivial (Rd d) := by
    have : NeZero d := ⟨by omega⟩
    infer_instance
  exact Measure.ae_ne volume u

/-! ### The potential of a mean-zero test function -/

/-- The data of a bounded function supported in a ball. -/
structure IsBump (η : TestRd d) (A R : ℝ) (y : Rd d) : Prop where
  abs_le : ∀ v, |η v| ≤ A
  eq_zero : ∀ v, R ≤ ‖v - y‖ → η v = 0

theorem IsBump.A_nonneg {η : TestRd d} {A R : ℝ} {y : Rd d} (h : IsBump η A R y) : 0 ≤ A :=
  (abs_nonneg _).trans (h.abs_le 0)

theorem IsBump.integral_abs_le {η : TestRd d} {A R : ℝ} {y : Rd d} (h : IsBump η A R y) (hR : 0 < R) :
    ∫ v, |η v| ≤ A * (R ^ d * vd d) := by
  have e : ∫ v, |η v| = ∫ v in ball y R, |η v| := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_).symm
    have : R ≤ ‖v - y‖ := by
      rwa [mem_ball, dist_eq_norm, not_lt] at hv
    rw [h.eq_zero v this, abs_zero]
  rw [e]
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure (Rd d))) (s := ball y R)
    (f := fun v => |η v|) (C := A) measure_ball_lt_top (fun v _ => by
      rw [Real.norm_of_nonneg (abs_nonneg _)]; exact h.abs_le v)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at h1
  have h2 : (volume.real (ball y R)) = R ^ d * vd d := volume_ball_toReal y hR
  rw [h2] at h1
  exact h1

/-- (S), near the support. -/
theorem abs_markovLogPot_le_near (hd : 1 ≤ d) {η : TestRd d} {A R : ℝ} {y : Rd d} (h : IsBump η A R y) (hR : 0 < R)
    (hη : ∫ v, η v = 0) {u : Rd d} (hu : ‖u - y‖ ≤ 16 * R) :
    |markovLogPot η u| ≤ A * (R ^ d * cNear d) := by
  have e : markovLogPot η u = ∫ v, -Real.log (‖u - v‖ / R) * η v := by
    unfold markovLogPot
    have h1 : Integrable fun v => -Real.log ‖u - v‖ * η v := integrable_mul_log hd η u
    have h2 : Integrable fun v => Real.log R * η v := (integrable_testOn η).const_mul _
    have h3 : ∫ v, Real.log R * η v = 0 := by rw [integral_const_mul, hη, mul_zero]
    calc ∫ v, -Real.log ‖u - v‖ * η v = ∫ v, (-Real.log ‖u - v‖ * η v + Real.log R * η v) := by
          rw [integral_add h1 h2, h3, add_zero]
      _ = ∫ v, -Real.log (‖u - v‖ / R) * η v := by
          refine integral_congr_ae ?_
          have hne := ae_ne_point hd u
          filter_upwards [hne] with v hv
          have hv0 : ‖u - v‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (Ne.symm hv))
          rw [Real.log_div hv0 hR.ne']
          ring
  rw [e]
  have e2 : ∫ v, -Real.log (‖u - v‖ / R) * η v = ∫ v in ball y R, -Real.log (‖u - v‖ / R) * η v := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_).symm
    have : R ≤ ‖v - y‖ := by
      rwa [mem_ball, dist_eq_norm, not_lt] at hv
    rw [h.eq_zero v this, mul_zero]
  rw [e2, ← Real.norm_eq_abs]
  have hA := h.A_nonneg
  have hmain := integral_abs_log_scaled_le hd hR hu
  have hint : IntegrableOn (fun v => |Real.log (‖u - v‖ / R)|) (ball y R) := integrableOn_abs_log_scaled hd hR hu
  have hbd := norm_integral_le_of_norm_le (hint.integrable.const_mul A) (ae_of_all _ fun v => (by
    rw [norm_mul, norm_neg, Real.norm_eq_abs, mul_comm, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (h.abs_le v) (abs_nonneg _) :
      ‖-Real.log (‖u - v‖ / R) * η v‖ ≤ A * |Real.log (‖u - v‖ / R)|))
  rw [integral_const_mul] at hbd
  exact hbd.trans (mul_le_mul_of_nonneg_left hmain hA)

/-- (S), far from the support. -/
theorem abs_markovLogPot_le_far (hd : 1 ≤ d) {η : TestRd d} {A R : ℝ} {y : Rd d} (h : IsBump η A R y) (hR : 0 < R)
    (hη : ∫ v, η v = 0) {u : Rd d} (hu : 2 * R ≤ ‖u - y‖) :
    |markovLogPot η u| ≤ (2 * R / ‖u - y‖) * (A * (R ^ d * vd d)) := by
  have huy : u - y ≠ 0 := by
    intro he
    rw [he, norm_zero] at hu
    linarith
  have hpos : 0 < ‖u - y‖ := norm_pos_iff.2 huy
  have e : markovLogPot η u = ∫ v, (-Real.log ‖u - v‖ + Real.log ‖u - y‖) * η v := by
    unfold markovLogPot
    have h1 : Integrable fun v => -Real.log ‖u - v‖ * η v := integrable_mul_log hd η u
    have h2 : Integrable fun v => Real.log ‖u - y‖ * η v := (integrable_testOn η).const_mul _
    have h3 : ∫ v, Real.log ‖u - y‖ * η v = 0 := by rw [integral_const_mul, hη, mul_zero]
    simp_rw [add_mul]
    rw [integral_add h1 h2, h3, add_zero]
  rw [e, ← Real.norm_eq_abs]
  have hbd : ∀ v, ‖(-Real.log ‖u - v‖ + Real.log ‖u - y‖) * η v‖ ≤ (2 * R / ‖u - y‖) * |η v| := by
    intro v
    by_cases hv : R ≤ ‖v - y‖
    · rw [h.eq_zero v hv]
      simp
    · have hv' : ‖v - y‖ < R := not_le.1 hv
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have e2 : u - v = (u - y) + (y - v) := by abel
      have hq : ‖y - v‖ ≤ ‖u - y‖ / 2 := by
        rw [norm_sub_rev]
        linarith
      have h4 := abs_log_norm_add_sub_le huy hq
      rw [← e2] at h4
      have e3 : -Real.log ‖u - v‖ + Real.log ‖u - y‖ = -(Real.log ‖u - v‖ - Real.log ‖u - y‖) := by ring
      rw [e3, abs_neg]
      refine h4.trans ?_
      rw [norm_sub_rev y v]
      exact div_le_div_of_nonneg_right (by linarith) hpos.le
  have hint : Integrable fun v => (2 * R / ‖u - y‖) * |η v| := ((integrable_testOn η).abs).const_mul _
  have h5 := norm_integral_le_of_norm_le hint (ae_of_all _ hbd)
  rw [integral_const_mul] at h5
  exact h5.trans (mul_le_mul_of_nonneg_left (h.integral_abs_le hR) (by positivity))

/-- The constant of (S). -/
noncomputable def cS (d : ℕ) : ℝ := 17 * cNear d + 3 * vd d

theorem cS_nonneg (d : ℕ) : 0 ≤ cS d := by
  have := cNear_nonneg d
  have := vd_nonneg d
  unfold cS
  positivity

/-- **(S).** `|Pη(u)| ≤ c A R^{d+1}/(|u-y| + R)` for mean-zero `η`. -/
theorem abs_markovLogPot_le (hd : 1 ≤ d) {η : TestRd d} {A R : ℝ} {y : Rd d} (h : IsBump η A R y) (hR : 0 < R)
    (hη : ∫ v, η v = 0) (u : Rd d) :
    |markovLogPot η u| ≤ cS d * A * R ^ (d + 1) / (‖u - y‖ + R) := by
  have hA := h.A_nonneg
  have hc := cNear_nonneg d
  have hv := vd_nonneg d
  have hden : 0 < ‖u - y‖ + R := by positivity
  rw [le_div_iff₀ hden]
  rcases le_or_gt (16 * R) ‖u - y‖ with hu | hu
  · have h1 := abs_markovLogPot_le_far hd h hR hη (u := u) (by linarith)
    have hpos : 0 < ‖u - y‖ := by linarith
    have h2 : |markovLogPot η u| * ‖u - y‖ ≤ 2 * R * (A * (R ^ d * vd d)) := by
      have := mul_le_mul_of_nonneg_right h1 hpos.le
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hpos.ne'] at this
      exact this.trans (le_of_eq (by field_simp))
    have h3 : |markovLogPot η u| * R ≤ |markovLogPot η u| * (‖u - y‖ / 16) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have h4 : (0 : ℝ) ≤ A * (R ^ d * vd d) * R := by positivity
    have h5 : (0 : ℝ) ≤ cNear d * A * R ^ (d + 1) := by positivity
    have e : cS d * A * R ^ (d + 1) = 17 * (cNear d * A * R ^ (d + 1)) + 3 * (A * (R ^ d * vd d) * R) := by
      unfold cS
      rw [pow_succ]
      ring
    rw [e]
    nlinarith
  · have h1 := abs_markovLogPot_le_near hd h hR hη hu.le
    have h2 : |markovLogPot η u| * (‖u - y‖ + R) ≤ (A * (R ^ d * cNear d)) * (17 * R) :=
      mul_le_mul h1 (by linarith) hden.le (by positivity)
    refine h2.trans ?_
    have e : cS d * A * R ^ (d + 1) = 17 * (cNear d * A * R ^ (d + 1)) + 3 * (A * (R ^ d * vd d) * R) := by
      unfold cS
      rw [pow_succ]
      ring
    rw [e]
    have h4 : (0 : ℝ) ≤ A * (R ^ d * vd d) * R := by positivity
    have e2 : (A * (R ^ d * cNear d)) * (17 * R) = 17 * (cNear d * A * R ^ (d + 1)) := by
      rw [pow_succ]
      ring
    rw [e2]
    linarith

/-- `B(φ, ψ) = ∫ φ Pψ`. -/
theorem logCovRd_eq_integral_mul_pot (φ ψ : TestRd d) : logCovRd φ ψ = ∫ x, φ x * markovLogPot ψ x := by
  unfold logCovRd markovLogPot
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  ring

/-- A sup bound for the potential on the support of `φ` bounds the form. -/
theorem abs_logCovRd_le_of_pot_le {φ ψ : TestRd d} {A₁ R₁ : ℝ} {x : Rd d} (h₁ : IsBump φ A₁ R₁ x) (hR₁ : 0 < R₁)
    {M : ℝ} (hM : ∀ u, ‖u - x‖ < R₁ → |markovLogPot ψ u| ≤ M) :
    |logCovRd φ ψ| ≤ (A₁ * (R₁ ^ d * vd d)) * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x (by simpa using hR₁))
  rw [logCovRd_eq_integral_mul_pot, ← Real.norm_eq_abs]
  have hbd : ∀ u, ‖φ u * markovLogPot ψ u‖ ≤ M * |φ u| := by
    intro u
    by_cases hu : R₁ ≤ ‖u - x‖
    · rw [h₁.eq_zero u hu]
      simp
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM u (not_le.1 hu)) (abs_nonneg _)
  have h5 := norm_integral_le_of_norm_le (((integrable_testOn φ).abs).const_mul M) (ae_of_all _ hbd)
  rw [integral_const_mul] at h5
  refine h5.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (h₁.integral_abs_le hR₁) hM0

/-- (D), far apart: the second difference of the logarithm. -/
theorem abs_logCovRd_far (hd : 1 ≤ d) {η₁ η₂ : TestRd d} {A₁ A₂ R : ℝ} {x y : Rd d} (h₁ : IsBump η₁ A₁ R x)
    (h₂ : IsBump η₂ A₂ R y) (hR : 0 < R) (m₁ : ∫ v, η₁ v = 0) (m₂ : ∫ v, η₂ v = 0) (hxy : 32 * R ≤ ‖x - y‖) :
    |logCovRd η₁ η₂| ≤ (A₁ * (R ^ d * vd d)) * ((A₂ * (R ^ d * vd d)) * (13 * R ^ 2 / ‖x - y‖ ^ 2)) := by
  have hz : x - y ≠ 0 := by
    intro he
    rw [he, norm_zero] at hxy
    linarith
  have hzpos : 0 < ‖x - y‖ := norm_pos_iff.2 hz
  have hA₁ := h₁.A_nonneg
  have hA₂ := h₂.A_nonneg
  have hv := vd_nonneg d
  -- the potential minus its value at `x`
  set F := markovLogPot η₂ with hF
  have hFcont : Continuous F := continuous_markovLogPot hd η₂
  have e1 : logCovRd η₁ η₂ = ∫ u, η₁ u * (F u - F x) := by
    rw [logCovRd_eq_integral_mul_pot]
    have h1 : Integrable fun u => η₁ u * F u :=
      (η₁.continuous.mul hFcont).integrable_of_hasCompactSupport η₁.hasCompactSupport.mul_right
    have h2 : Integrable fun u => η₁ u * F x := (integrable_testOn η₁).mul_const _
    have h3 : ∫ u, η₁ u * F x = 0 := by rw [integral_mul_const, m₁, zero_mul]
    simp_rw [mul_sub]
    rw [integral_sub h1 h2, h3, sub_zero]
  have hdiff : ∀ u, ‖u - x‖ < R → |F u - F x| ≤ (A₂ * (R ^ d * vd d)) * (13 * R ^ 2 / ‖x - y‖ ^ 2) := by
    intro u hu
    have e2 : F u - F x = ∫ v, (-Real.log ‖u - v‖ + Real.log ‖x - v‖ + Real.log ‖u - y‖ - Real.log ‖x - y‖) * η₂ v := by
      simp only [hF, markovLogPot]
      have i1 : Integrable fun v => -Real.log ‖u - v‖ * η₂ v := integrable_mul_log hd η₂ u
      have i2 : Integrable fun v => -Real.log ‖x - v‖ * η₂ v := integrable_mul_log hd η₂ x
      have i3 : Integrable fun v => (Real.log ‖u - y‖ - Real.log ‖x - y‖) * η₂ v := (integrable_testOn η₂).const_mul _
      have h3 : ∫ v, (Real.log ‖u - y‖ - Real.log ‖x - y‖) * η₂ v = 0 := by rw [integral_const_mul, m₂, mul_zero]
      calc (∫ v, -Real.log ‖u - v‖ * η₂ v) - ∫ v, -Real.log ‖x - v‖ * η₂ v
          = (∫ v, (-Real.log ‖u - v‖ * η₂ v - -Real.log ‖x - v‖ * η₂ v)) +
              ∫ v, (Real.log ‖u - y‖ - Real.log ‖x - y‖) * η₂ v := by
            rw [integral_sub i1 i2, h3, add_zero]
        _ = _ := by
            have i12 : Integrable fun v => -Real.log ‖u - v‖ * η₂ v - -Real.log ‖x - v‖ * η₂ v := i1.sub i2
            rw [← integral_add i12 i3]
            refine integral_congr_ae (ae_of_all _ fun v => ?_)
            simp only
            ring
    rw [e2, ← Real.norm_eq_abs]
    have hbd : ∀ v, ‖(-Real.log ‖u - v‖ + Real.log ‖x - v‖ + Real.log ‖u - y‖ - Real.log ‖x - y‖) * η₂ v‖ ≤
        (13 * R ^ 2 / ‖x - y‖ ^ 2) * |η₂ v| := by
      intro v
      by_cases hv' : R ≤ ‖v - y‖
      · rw [h₂.eq_zero v hv']
        simp
      · have hvy : ‖v - y‖ < R := not_le.1 hv'
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hp : ‖u - x‖ ≤ ‖x - y‖ / 8 := by linarith
        have hq : ‖y - v‖ ≤ ‖x - y‖ / 8 := by
          rw [norm_sub_rev]
          linarith
        have h4 := abs_log_norm_second_diff_le hz hp hq
        have e3 : x - y + (u - x) + (y - v) = u - v := by abel
        have e4 : x - y + (u - x) = u - y := by abel
        have e5 : x - y + (y - v) = x - v := by abel
        rw [e3, e4, e5] at h4
        have e6 : -Real.log ‖u - v‖ + Real.log ‖x - v‖ + Real.log ‖u - y‖ - Real.log ‖x - y‖ =
            -(Real.log ‖u - v‖ - Real.log ‖u - y‖ - Real.log ‖x - v‖ + Real.log ‖x - y‖) := by ring
        rw [e6, abs_neg]
        refine h4.trans ?_
        have h7 : ‖u - x‖ * ‖y - v‖ ≤ R * R := by
          refine mul_le_mul hu.le ?_ (norm_nonneg _) hR.le
          rw [norm_sub_rev]
          exact hvy.le
        have h8 : 0 < ‖x - y‖ ^ 2 := by positivity
        refine div_le_div_of_nonneg_right ?_ h8.le
        nlinarith
    have h5 := norm_integral_le_of_norm_le (((integrable_testOn η₂).abs).const_mul (13 * R ^ 2 / ‖x - y‖ ^ 2))
      (ae_of_all _ hbd)
    rw [integral_const_mul] at h5
    refine h5.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (h₂.integral_abs_le hR) (by positivity)
  rw [e1, ← Real.norm_eq_abs]
  set M := (A₂ * (R ^ d * vd d)) * (13 * R ^ 2 / ‖x - y‖ ^ 2) with hM
  have hM0 : 0 ≤ M := by positivity
  have hbd : ∀ u, ‖η₁ u * (F u - F x)‖ ≤ M * |η₁ u| := by
    intro u
    by_cases hu : R ≤ ‖u - x‖
    · rw [h₁.eq_zero u hu]
      simp
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hdiff u (not_le.1 hu)) (abs_nonneg _)
  have h5 := norm_integral_le_of_norm_le (((integrable_testOn η₁).abs).const_mul M) (ae_of_all _ hbd)
  rw [integral_const_mul] at h5
  refine h5.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (h₁.integral_abs_le hR) hM0

/-- The constant of (D). -/
noncomputable def cD (d : ℕ) : ℝ := 1089 * (cS d * vd d) + 26 * vd d ^ 2

theorem cD_nonneg (d : ℕ) : 0 ≤ cD d := by
  have := cS_nonneg d
  have := vd_nonneg d
  unfold cD
  positivity

/-- **(D).** `|B(η₁, η₂)| ≤ c A₁ A₂ R^{2d+2}/(|x-y| + R)²` for mean-zero `η₁, η₂`. -/
theorem abs_logCovRd_le (hd : 1 ≤ d) {η₁ η₂ : TestRd d} {A₁ A₂ R : ℝ} {x y : Rd d} (h₁ : IsBump η₁ A₁ R x)
    (h₂ : IsBump η₂ A₂ R y) (hR : 0 < R) (m₁ : ∫ v, η₁ v = 0) (m₂ : ∫ v, η₂ v = 0) :
    |logCovRd η₁ η₂| ≤ cD d * A₁ * A₂ * R ^ (2 * d + 2) / (‖x - y‖ + R) ^ 2 := by
  have hA₁ := h₁.A_nonneg
  have hA₂ := h₂.A_nonneg
  have hv := vd_nonneg d
  have hcS := cS_nonneg d
  have hden : 0 < ‖x - y‖ + R := by positivity
  rw [le_div_iff₀ (by positivity)]
  have ePow : R ^ (2 * d + 2) = (R ^ d) ^ 2 * R ^ 2 := by ring
  rcases le_or_gt (32 * R) ‖x - y‖ with hxy | hxy
  · have h1 := abs_logCovRd_far hd h₁ h₂ hR m₁ m₂ hxy
    have hpos : 0 < ‖x - y‖ := by linarith
    have h2 : (‖x - y‖ + R) ^ 2 ≤ 2 * ‖x - y‖ ^ 2 := by nlinarith
    have h3 : |logCovRd η₁ η₂| * ‖x - y‖ ^ 2 ≤ (A₁ * (R ^ d * vd d)) * ((A₂ * (R ^ d * vd d)) * (13 * R ^ 2)) := by
      have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ ‖x - y‖ ^ 2)
      refine this.trans (le_of_eq ?_)
      field_simp
    have h4 : |logCovRd η₁ η₂| * (‖x - y‖ + R) ^ 2 ≤ 2 * ((A₁ * (R ^ d * vd d)) * ((A₂ * (R ^ d * vd d)) * (13 * R ^ 2))) := by
      have := mul_le_mul_of_nonneg_left h2 (abs_nonneg (logCovRd η₁ η₂))
      nlinarith
    refine h4.trans ?_
    rw [ePow]
    unfold cD
    have h5 : (0 : ℝ) ≤ (cS d * vd d) * A₁ * A₂ * ((R ^ d) ^ 2 * R ^ 2) := by positivity
    have e : 2 * ((A₁ * (R ^ d * vd d)) * ((A₂ * (R ^ d * vd d)) * (13 * R ^ 2))) =
        26 * vd d ^ 2 * A₁ * A₂ * ((R ^ d) ^ 2 * R ^ 2) := by ring
    rw [e]
    nlinarith
  · -- near: `(S)` on the support of `η₁`
    have hM : ∀ u, ‖u - x‖ < R → |markovLogPot η₂ u| ≤ cS d * A₂ * R ^ d := by
      intro u _
      have h1 := abs_markovLogPot_le hd h₂ hR m₂ u
      refine h1.trans ?_
      rw [div_le_iff₀ (by positivity), pow_succ]
      have h2 : (0 : ℝ) ≤ cS d * A₂ * R ^ d := by positivity
      nlinarith [norm_nonneg (u - y)]
    have h1 := abs_logCovRd_le_of_pot_le h₁ hR hM
    have h2 : (‖x - y‖ + R) ^ 2 ≤ 1089 * R ^ 2 := by nlinarith [norm_nonneg (x - y)]
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    refine h3.trans ?_
    rw [ePow]
    unfold cD
    have h5 : (0 : ℝ) ≤ 26 * vd d ^ 2 * A₁ * A₂ * ((R ^ d) ^ 2 * R ^ 2) := by positivity
    have e : A₁ * (R ^ d * vd d) * (cS d * A₂ * R ^ d) * (1089 * R ^ 2) =
        1089 * (cS d * vd d) * A₁ * A₂ * ((R ^ d) ^ 2 * R ^ 2) := by ring
    rw [e]
    nlinarith

end GMCTilings
