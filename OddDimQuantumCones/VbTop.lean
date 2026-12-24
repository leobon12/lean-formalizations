import OddDimQuantumCones.VbIncr
import OddDimQuantumCones.VbShift
import OddDimQuantumCones.KdKernel

/-!
# Bounds for the increments of the primitive of the top kernel `q_d^{(m-1)}`, `d = 2m + 1`

The instance of `kPrim_incr_sq_le`, `kPrim_incr_sq_ge` for `k = qdD (2m+1) (m-1)`, for increments of both signs, and in the
reflected form `x ↦ kPrim k (t + r - x) - kPrim k (t - x)` in which the second moment formula gives it.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology Real

namespace OddDimQuantumCones.Vb

/-! ### The top kernel -/

/-- The two upper bounds of the top kernel, with one constant. -/
lemma exists_bounds_top {m : ℕ} (hm : 1 ≤ m) : ∃ C : ℝ, 0 ≤ C ∧
    (∀ x, 0 < x → x ≤ 2 → |Kd.qdD (2 * m + 1) (m - 1) x| ≤ C * x ^ (-(1 / 2 : ℝ))) ∧
    ∀ x, 1 ≤ x → |Kd.qdD (2 * m + 1) (m - 1) x| ≤ C * exp (-2 * x) := by
  obtain ⟨A, hA, h0⟩ := Kd.abs_qdD_top_le hm
  obtain ⟨B, _, h1⟩ := Kd.abs_qdD_le_exp (2 * m + 1) (m - 1)
  exact ⟨max A B, hA.trans (le_max_left _ _),
    fun x hx hx2 => (h0 x hx hx2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    fun x hx => (h1 x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)⟩

lemma integrableOn_top {m : ℕ} (hm : 1 ≤ m) : IntegrableOn (Kd.qdD (2 * m + 1) (m - 1)) (Ioi 0) :=
  Kd.integrableOn_qdD (by omega)

/-- **The top kernel, upper bound.** -/
theorem qdD_incr_sq_le {m : ℕ} (hm : 1 ≤ m) : ∃ C' : ℝ, 0 < C' ∧ ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
    ∫ x, (kPrim (Kd.qdD (2 * m + 1) (m - 1)) (x + r) - kPrim (Kd.qdD (2 * m + 1) (m - 1)) x) ^ 2 ≤
      C' * (r ^ 2 * log (1 / r)) := by
  obtain ⟨C, hC, h0, h1⟩ := exists_bounds_top hm
  exact kPrim_incr_sq_le hC (integrableOn_top hm) h0 h1

/-- **The top kernel, lower bound.** -/
theorem qdD_incr_sq_ge {m : ℕ} (hm : 1 ≤ m) : ∃ c' r₀ : ℝ, 0 < c' ∧ 0 < r₀ ∧ r₀ ≤ 1 / 2 ∧
    ∀ r : ℝ, 0 < r → r ≤ r₀ → c' * (r ^ 2 * log (1 / r)) ≤
      ∫ x, (kPrim (Kd.qdD (2 * m + 1) (m - 1)) (x + r) - kPrim (Kd.qdD (2 * m + 1) (m - 1)) x) ^ 2 := by
  obtain ⟨C, hC, h0, h1⟩ := exists_bounds_top hm
  exact kPrim_incr_sq_ge hC (integrableOn_top hm) h0 h1 (Kd.qdD_lower hm)

/-- **The top kernel, both bounds**, for increments of both signs, uniformly in `t`, in the form in which the second
moment formula `Vk.integral_sq_kernelComb` gives the variance in (7.2). -/
theorem qdD_incr_sq_bounds {m : ℕ} (hm : 1 ≤ m) : ∃ c C r₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < r₀ ∧ r₀ ≤ 1 / 2 ∧
    ∀ t r : ℝ, r ≠ 0 → |r| ≤ r₀ →
      Integrable (fun x => (kPrim (Kd.qdD (2 * m + 1) (m - 1)) (t + r - x) -
        kPrim (Kd.qdD (2 * m + 1) (m - 1)) (t - x)) ^ 2) ∧
      c * (r ^ 2 * log (1 / |r|)) ≤ ∫ x, (kPrim (Kd.qdD (2 * m + 1) (m - 1)) (t + r - x) -
        kPrim (Kd.qdD (2 * m + 1) (m - 1)) (t - x)) ^ 2 ∧
      ∫ x, (kPrim (Kd.qdD (2 * m + 1) (m - 1)) (t + r - x) -
        kPrim (Kd.qdD (2 * m + 1) (m - 1)) (t - x)) ^ 2 ≤ C * (r ^ 2 * log (1 / |r|)) := by
  obtain ⟨A, hA, h0, h1⟩ := exists_bounds_top hm
  obtain ⟨C, hC, hle⟩ := qdD_incr_sq_le hm
  obtain ⟨c, r₀, hc, hr₀, hr₀2, hge⟩ := qdD_incr_sq_ge hm
  refine ⟨c, C, r₀, hc, hC, hr₀, hr₀2, fun t r hr hrr => ?_⟩
  have hr0 : 0 < |r| := abs_pos.2 hr
  rw [integral_incr_sq_reflect, ← integral_incr_sq_abs, ← sq_abs r]
  exact ⟨integrable_incr_sq_reflect (integrable_incr_sq_of_abs
    (integrable_kPrim_incr_sq hA (integrableOn_top hm) h0 h1 hr0 (hrr.trans hr₀2))) t,
    hge _ hr0 hrr, hle _ hr0 (hrr.trans hr₀2)⟩

end OddDimQuantumCones.Vb
