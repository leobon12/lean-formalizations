import ThickPoints.MeDefs
import ThickPoints.StatementCheckField

/-!
# Step H11a: consequences for one distribution

If `Close ρ ρ' g`, then `ρ` and `ρ'` give the same lower slopes along every curve and at every point, and the same thick sets.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open scoped unitInterval

namespace ThickPoints.Me

variable {d : ℕ} {ρ ρ' : SmoothDensity d} {g : Distribution d}

/-- Locally uniformly in `x`, the two quotients differ by less than `η` for all small `ε`. -/
theorem Close.eventually_div (H : Close ρ ρ' g) (r : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε : Scale in smallScales, ∀ x : Space d, ‖x‖ ≤ r → |smoothed ρ ε g x / Real.log (1 / ε.1) - smoothed ρ' ε g x / Real.log (1 / ε.1)| ≤ η := by
  have hl := Real.log_pos one_lt_two
  obtain ⟨e, he, h⟩ := H r 2⁻¹ 1 (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((he.eventually (Iio_mem_nhds (mul_pos hη hl))).and (eventually_gt_atTop 0))
  refine ST.eventually_smallScales.2 ⟨2⁻¹ ^ (N + 1), by positivity, fun ε hε x hx => ?_⟩
  have h1 : ε.1 ≤ 1 := hε.le.trans (pow_le_one₀ (by norm_num) (by norm_num))
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one ε.2 h1 (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
  have hNn : N ≤ n := by
    by_contra hc
    have : (2⁻¹ : ℝ) ^ (N + 1) ≤ 2⁻¹ ^ (n + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  obtain ⟨h2, h3⟩ := hN n hNn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 h3
  have h4 : e n < η * Real.log 2 * n := (div_lt_iff₀ hn0).1 h2
  have h5 : ε.1 ∈ Icc (2⁻¹ * (2 : ℝ)⁻¹ ^ n) (1 * (2 : ℝ)⁻¹ ^ n) := ⟨by rw [← pow_succ']; exact hn1.le, by rw [one_mul]; exact hn2⟩
  have h6 := h n ε ε x x hx (by rw [sub_self, norm_zero]; positivity) h5 h5
  have h7 : n * Real.log 2 ≤ Real.log (1 / ε.1) := by
    have := Real.log_le_log ε.2 hn2
    rw [Real.log_pow, Real.log_inv] at this
    rw [one_div, Real.log_inv]; linarith
  have h8 : 0 < Real.log (1 / ε.1) := (mul_pos hn0 hl).trans_le h7
  rw [← sub_div, abs_div, abs_of_pos h8, div_le_iff₀ h8]
  nlinarith [mul_le_mul_of_nonneg_left h7 hη.le]

theorem Close.curveSlope_le (H : Close ρ ρ' g) (P : Curve d) : curveSlope ρ g P ≤ curveSlope ρ' g P := by
  obtain ⟨r, hr⟩ := (isCompact_range P.continuous.norm).bddAbove
  refine ST.liminf_le_of_error fun η hη => ?_
  filter_upwards [H.eventually_div r hη] with ε hε
  refine (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot η)) (Or.inl (EReal.coe_ne_top η))).1 (le_iInf fun t => ?_)
  refine (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot η)) (Or.inl (EReal.coe_ne_top η))).2 ((iInf_le _ t).trans ?_)
  rw [← EReal.coe_add]
  exact EReal.coe_le_coe_iff.2 (by linarith [(abs_le.1 (hε (P t) (hr ⟨t, rfl⟩))).2])

theorem Close.symm (H : Close ρ ρ' g) : Close ρ' ρ g := by
  intro r c C hc
  obtain ⟨e, he, h⟩ := H (r + |C|) c C hc
  refine ⟨e, he, fun n ε ε' x y h1 h2 h3 h4 => ?_⟩
  have h5 : ‖y‖ ≤ r + |C| := by
    have a1 := norm_sub_le x (x - y)
    rw [sub_sub_cancel] at a1
    have a2 : C * (2 : ℝ)⁻¹ ^ n ≤ |C| * 1 := mul_le_mul (le_abs_self C) (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity) (abs_nonneg C)
    linarith
  rw [abs_sub_comm]
  exact h n ε' ε y x h5 (by rw [norm_sub_rev]; exact h2) h4 h3

/-- The uniform lower slope along every curve does not depend on the density. -/
theorem Close.curveSlope_eq (H : Close ρ ρ' g) (P : Curve d) : curveSlope ρ g P = curveSlope ρ' g P := (H.curveSlope_le P).antisymm (H.symm.curveSlope_le P)

theorem Close.slope_eq (H : Close ρ ρ' g) (x : Space d) : slope ρ g x = slope ρ' g x := by
  rw [← ST.curveSlope_const, ← ST.curveSlope_const, H.curveSlope_eq]

theorem Close.thick_eq (H : Close ρ ρ' g) (α : ℝ) : thick ρ g α = thick ρ' g α := by
  ext x; simp only [thick, mem_ofPred_eq, H.slope_eq]

end ThickPoints.Me
