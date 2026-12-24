import ThickPoints.QkDefs
import ThickPoints.QgMain

/-!
# Step M13: the profile `κ(q) = c_d (1-q)₊⁶` of the kernel, its derivative and second-order Taylor bound on `[0,∞)`
-/

set_option autoImplicit false
noncomputable section
open Set
open PositiveQMetric

namespace ThickPoints.Qk

variable {d : ℕ}

variable (d) in
/-- `κ(q) = c_d (1-q)₊⁶`. -/
def kap (q : ℝ) : ℝ := Qg.cK d * max 0 (1 - q) ^ 6

variable (d) in
/-- `κ'(q) = -6 c_d (1-q)₊⁵`. -/
def kap1 (q : ℝ) : ℝ := -(6 * Qg.cK d * max 0 (1 - q) ^ 5)

theorem kern_eq_kap (x : Space d) : RT8.kern d x = kap d (‖x‖ ^ 2) := rfl

theorem kern_smul (s : ℝ) (x : Space d) : RT8.kern d (s • x) = kap d (s ^ 2 * ‖x‖ ^ 2) := by
  rw [kern_eq_kap, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem hasDerivAt_kap (q : ℝ) : HasDerivAt (kap d) (kap1 d q) q := by
  have h1 := Qg.hasDerivAt_maxPow 4 (1 - q)
  have h2 := (h1.comp q ((hasDerivAt_id q).const_sub 1)).const_mul (Qg.cK d)
  exact h2.congr_deriv (by rw [kap1]; push_cast; ring)

theorem mp_mem {q : ℝ} (hq : 0 ≤ q) : 0 ≤ max 0 (1 - q) ∧ max 0 (1 - q) ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩

theorem abs_kap_le {q : ℝ} (hq : 0 ≤ q) : |kap d q| ≤ Qg.cK d := by
  have h := mp_mem hq
  have hc := (Qg.cK_pos (d := d)).le
  rw [kap, abs_mul, abs_of_nonneg hc, abs_of_nonneg (pow_nonneg h.1 _)]
  exact mul_le_of_le_one_right hc (pow_le_one₀ h.1 h.2)

theorem abs_kap1_le {q : ℝ} (hq : 0 ≤ q) : |kap1 d q| ≤ 6 * Qg.cK d := by
  have h := mp_mem hq
  have hc : 0 ≤ 6 * Qg.cK d := by linarith [Qg.cK_pos (d := d)]
  rw [kap1, abs_neg, abs_mul, abs_of_nonneg hc, abs_of_nonneg (pow_nonneg h.1 _)]
  exact mul_le_of_le_one_right hc (pow_le_one₀ h.1 h.2)

theorem kap_eq_zero {q : ℝ} (hq : 1 ≤ q) : kap d q = 0 := by rw [kap, max_eq_left (by linarith), zero_pow (by norm_num), mul_zero]

theorem kap1_eq_zero {q : ℝ} (hq : 1 ≤ q) : kap1 d q = 0 := by rw [kap1, max_eq_left (by linarith), zero_pow (by norm_num), mul_zero, neg_zero]

theorem abs_kap_sub_le {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) : |kap d r - kap d q| ≤ 6 * Qg.cK d * |r - q| :=
  (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (fun x _ => (hasDerivAt_kap (d := d) x).hasDerivWithinAt) (fun _ hx => abs_kap1_le hx) hq hr

theorem abs_kap1_sub_le {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) : |kap1 d r - kap1 d q| ≤ 30 * Qg.cK d * |r - q| := by
  have hc := (Qg.cK_pos (d := d)).le
  have hd : ∀ x : ℝ, HasDerivAt (kap1 d) (30 * Qg.cK d * max 0 (1 - x) ^ 4) x := fun x => by
    have h1 := Qg.hasDerivAt_maxPow 3 (1 - x)
    have h2 := ((h1.comp x ((hasDerivAt_id x).const_sub 1)).const_mul (6 * Qg.cK d)).neg
    exact h2.congr_deriv (by push_cast; ring)
  refine (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (fun x _ => (hd x).hasDerivWithinAt) (fun x hx => ?_) hq hr
  have h := mp_mem hx
  have hc : 0 ≤ 30 * Qg.cK d := by linarith
  rw [Real.norm_of_nonneg (mul_nonneg hc (pow_nonneg h.1 _))]
  exact mul_le_of_le_one_right hc (pow_le_one₀ h.1 h.2)

/-- Second-order Taylor bound. -/
theorem kap_taylor {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) : |kap d r - kap d q - kap1 d q * (r - q)| ≤ 30 * Qg.cK d * |r - q| ^ 2 := by
  have hs : Convex ℝ (Ici (0 : ℝ) ∩ Metric.closedBall q |r - q|) := (convex_Ici _).inter (convex_closedBall _ _)
  have hd : ∀ x : ℝ, HasDerivAt (fun x => kap d x - x * kap1 d q) (kap1 d x - kap1 d q) x := fun x =>
    ((hasDerivAt_kap x).sub ((hasDerivAt_id x).mul_const (kap1 d q))).congr_deriv (by rw [one_mul])
  have h := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 30 * Qg.cK d * |r - q|) (fun x _ => (hd x).hasDerivWithinAt) (fun x hx => ?_)
    ⟨hq, Metric.mem_closedBall_self (abs_nonneg _)⟩ ⟨hr, by rw [Metric.mem_closedBall, Real.dist_eq]⟩
  · rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    refine (le_of_eq ?_).trans (h.trans_eq (by ring))
    congr 1; ring
  · have h2 := Metric.mem_closedBall.1 hx.2
    rw [Real.dist_eq] at h2
    exact (abs_kap1_sub_le hq hx.1).trans (mul_le_mul_of_nonneg_left h2 (by linarith [Qg.cK_pos (d := d)]))

end ThickPoints.Qk
