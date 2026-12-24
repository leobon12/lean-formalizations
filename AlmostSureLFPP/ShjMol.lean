import AlmostSureLFPP.StatementCutoffs
import PositiveQMetric.S11.NoiseKeepingFine

/-!
# J14, second part: mollification and the deterministic estimates

`(F ∗ κ_ε)(x) = ∫ κ(w) F(x - εw) dw`, so `|F ∗ κ_ε(x) - F' ∗ κ_ε'(x)|` is at most the supremum over `w ∈ supp κ` of `|F(x - εw) - F'(x - ε'w)|`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge
open HigherDimLQGMetric (ofCont)
open scoped NNReal ENNReal

namespace AlmostSureLFPP.Shj
variable {d : ℕ}

theorem mollify_ofCont_eq (κ : Mollifier d) (ε : Scale) (F : C(Space d, ℝ)) (x : Space d) :
    mollify κ ε (ofCont F) x = ∫ w, κ.1 w * F (x - ε.1 • w) := by
  rw [S11.mollify_ofCont_apply]
  set f : Space d → ℝ := fun w => κ.1 w * F (x - ε.1 • w) with hf
  have h1 : ∀ y, mollifierTest κ ε x y * F y = (ε.1 ^ d)⁻¹ * f (ε.1⁻¹ • (x - y)) := fun y => by
    simp only [hf, mollifierTest_apply, smul_inv_smul₀ ε.2.ne', sub_sub_cancel]; ring
  have h2 : ∫ y, f (ε.1⁻¹ • y) = ε.1 ^ d * ∫ w, f w := by
    have h := Measure.integral_comp_smul_of_nonneg volume f ε.1⁻¹ (hR := inv_nonneg.2 ε.2.le)
    have hr : Module.finrank ℝ (Space d) = d := finrank_euclideanSpace_fin
    rwa [hr, inv_pow, inv_inv, smul_eq_mul] at h
  simp_rw [h1]
  rw [integral_const_mul, integral_sub_left_eq_self (fun u => f (ε.1⁻¹ • u)) volume x, h2, inv_mul_cancel_left₀ (pow_ne_zero _ ε.2.ne')]

/-- The difference of two mollified functions at two cutoffs. -/
theorem abs_mollify_sub_le (κ : Mollifier d) (ε ε' : Scale) (F F' : C(Space d, ℝ)) (x : Space d) {η : ℝ}
    (h : ∀ w ∈ tsupport κ.1, |F (x - ε.1 • w) - F' (x - ε'.1 • w)| ≤ η) : |mollify κ ε (ofCont F) x - mollify κ ε' (ofCont F') x| ≤ η := by
  have hκc : Continuous fun w => κ.1 w := κ.1.contDiff.continuous
  have hκs : HasCompactSupport fun w => κ.1 w := κ.1.hasCompactSupport
  have hi : ∀ (e : Scale) (f : C(Space d, ℝ)), Integrable fun w => κ.1 w * f (x - e.1 • w) := fun e f => by
    have hc : Continuous fun w => κ.1 w * f (x - e.1 • w) := by fun_prop
    exact hc.integrable_of_hasCompactSupport hκs.mul_right
  have hk : Integrable fun w => κ.1 w * η := (hκc.integrable_of_hasCompactSupport hκs).mul_const η
  rw [mollify_ofCont_eq, mollify_ofCont_eq, ← integral_sub (hi ε F) (hi ε' F'), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hk (Eventually.of_forall fun w => ?_)).trans (le_of_eq ?_)
  · rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (κ.2.1 w)]
    by_cases h0 : κ.1 w = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left (h w (subset_tsupport _ h0)) (κ.2.1 w)
  · rw [integral_mul_const, κ.2.2.2, one_mul]

/-- `n^{-α} - (n+1)^{-α} ≤ α n^{-α-1}`. -/
theorem rpow_sub_le {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) ^ (-α) - (n + 1 : ℝ) ^ (-α) ≤ α * (n : ℝ) ^ (-(α + 1)) := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  have hb := one_add_mul_self_le_rpow_one_add (s := 1 / (n : ℝ)) (by have : (0 : ℝ) < 1 / n := by positivity
                                                                     linarith) (p := 1 + α) (by linarith)
  have hr : (1 + 1 / (n : ℝ)) = (n + 1) / n := by field_simp
  have hq : (0 : ℝ) < (n + 1) / n := by positivity
  -- `(n/(n+1))^α ≥ 1 - α/n`
  have h2 : 1 - α * (1 / n) ≤ ((n + 1 : ℝ) / n) ^ (-α) := by
    have e := Real.add_one_le_exp (-(α * (1 / n)))
    have h3 : Real.exp (-(α * (1 / n))) ≤ ((n + 1 : ℝ) / n) ^ (-α) := by
      rw [Real.rpow_def_of_pos hq]
      refine Real.exp_le_exp.2 ?_
      have h4 := Real.log_le_sub_one_of_pos hq
      have h5 : ((n + 1 : ℝ) / n) - 1 = 1 / n := by field_simp; ring
      rw [h5] at h4
      nlinarith
    linarith
  have h6 : (n + 1 : ℝ) ^ (-α) = (n : ℝ) ^ (-α) * ((n + 1 : ℝ) / n) ^ (-α) := by
    rw [← Real.mul_rpow h.le hq.le]; congr 1; field_simp
  have h7 : (n : ℝ) ^ (-(α + 1)) = (n : ℝ) ^ (-α) * (1 / n) := by
    rw [neg_add, Real.rpow_add h, Real.rpow_neg_one, one_div]
  have h8 : (0 : ℝ) < (n : ℝ) ^ (-α) := Real.rpow_pos_of_pos h _
  rw [h6, h7]
  nlinarith [mul_le_mul_of_nonneg_left h2 h8.le]

/-- The depth of a cutoff between `(n+1)^{-α}` and `n^{-α}`. -/
theorem cutT_mem {α : ℝ} {n : ℕ} (hn : 1 ≤ n) (hα : 0 < α) (ε : Scale) (h : ε.1 ∈ Icc ((n + 1 : ℝ) ^ (-α)) ((n : ℝ) ^ (-α))) :
    (cutT ε.1 : ℝ) ∈ Icc (α * Real.logb 2 n) (α * Real.logb 2 ((n + 1 : ℕ) : ℝ)) := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have e : Real.logb 2 (1 / ε.1) = -Real.logb 2 ε.1 := by rw [one_div, Real.logb_inv]
  have h1 := Real.logb_le_logb_of_le one_lt_two (Real.rpow_pos_of_pos (by positivity) _) h.1
  have h2 := Real.logb_le_logb_of_le one_lt_two ε.2 h.2
  rw [Real.logb_rpow_eq_mul_logb_of_pos (by positivity)] at h1
  rw [Real.logb_rpow_eq_mul_logb_of_pos h0] at h2
  have h3 : 0 ≤ α * Real.logb 2 n := mul_nonneg hα.le (Real.logb_nonneg one_lt_two h1n)
  rw [cutT, Real.coe_toNNReal _ (by rw [e]; linarith), e]
  push_cast
  constructor <;> linarith

/-- A continuous function on a cube: `|G(x) - G(x')| ≤ η` for `x, x'` in the ball of radius `r` at distance `≤ δ`. -/
theorem exists_unif (G : C(Space d, ℝ)) (r : ℝ) {η : ℝ} (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ ∀ x x', ‖x‖ ≤ r → ‖x'‖ ≤ r → ‖x - x'‖ ≤ δ → |G x - G x'| ≤ η := by
  have h := (isCompact_closedBall (0 : Space d) r).uniformContinuousOn_of_continuous G.continuous.continuousOn
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 h η hη
  refine ⟨δ / 2, half_pos hδ, fun x x' hx hx' hxx => ?_⟩
  have := h x (by simpa using hx) x' (by simpa using hx') (by rw [dist_eq_norm]; linarith)
  exact (Real.dist_eq _ _ ▸ this).le

end AlmostSureLFPP.Shj
