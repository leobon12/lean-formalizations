import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# `StP7`: the numbers of `core`

`J` is the number of levels, `c₄ m ≤ J ≤ 2c₄m`; `CD`, `cD` are the constants of `StD1`, `CB` the one of the good bands.
-/

set_option autoImplicit false
noncomputable section

namespace ChargeContinuity.P7

/-- the threshold of `StD1` with `N = J/(2CD)` -/
theorem num_thr {CD c c₄ δ H k₀ F L m J : ℝ} (hCD : 0 < CD) (hc : 0 < c) (hm : 0 < m) (hδ1 : δ ≤ 1) (hF : 0 ≤ F) (hH : 0 ≤ H) (hk : 0 ≤ k₀) (hL : 0 ≤ L) (hc3 : (CD + 1) * c ≤ c₄ / 2) (hJ : c₄ * m ≤ J) (hsum : H + k₀ + (F + (1 + L)) ≤ c * δ * m) :
    CD * (J / (2 * CD) + k₀) + F ≤ J := by
  have e1 : CD * (J / (2 * CD) + k₀) = J / 2 + CD * k₀ := by field_simp
  have e2 : k₀ + F ≤ c * m := by
    have h1 : c * δ * m ≤ c * m := by
      have := mul_le_mul_of_nonneg_left hδ1 (mul_pos hc hm).le
      linarith
    linarith
  have e3 : (CD + 1) * (k₀ + F) ≤ (CD + 1) * (c * m) := mul_le_mul_of_nonneg_left e2 (by positivity)
  have e4 : (CD + 1) * (c * m) ≤ c₄ / 2 * m := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc3 hm.le
  have e5 : 0 ≤ CD * F := by positivity
  have e6 : (CD + 1) * (k₀ + F) = CD * k₀ + CD * F + k₀ + F := by ring
  rw [e1]
  linarith

/-- the cost of the exits -/
theorem num_cost {K₀ c c₁ c₄ b s δ H L m J : ℝ} (hK : 0 < K₀) (hc1 : 0 < c₁) (hm : 0 < m) (hδ : 0 < δ) (hb : 0 ≤ b) (hs : s ≤ b) (hH : 0 ≤ H) (hL : Real.log K₀ ≤ L) (hL0 : 0 ≤ L) (hc2 : (b + 2) * c ≤ c₁ * c₄) (hJ : c₄ * m ≤ J)
    (hsum : H + L ≤ c * δ * m) : K₀ * Real.exp (s * H - c₁ * δ * J) ≤ Real.exp (-(c * δ * m)) := by
  nth_rewrite 1 [← Real.exp_log hK]
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have e1 : s * H ≤ b * (c * δ * m) := mul_le_mul hs (by linarith) hH hb
  have e3 : (b + 2) * c * (δ * m) ≤ c₁ * c₄ * (δ * m) := mul_le_mul_of_nonneg_right hc2 (by positivity)
  have e4 : c₁ * δ * (c₄ * m) ≤ c₁ * δ * J := mul_le_mul_of_nonneg_left hJ (by positivity)
  have e5 : (b + 2) * c * (δ * m) = b * (c * δ * m) + 2 * (c * δ * m) := by ring
  have e6 : c₁ * c₄ * (δ * m) = c₁ * δ * (c₄ * m) := by ring
  linarith

/-- the probability -/
theorem num_prob {CB CD cD c c₄ X m J : ℝ} (hCB : 0 < CB) (hCD : 0 < CD) (hcD : 0 < cD) (hc₄ : 0 < c₄) (hm : 0 < m) (hX : 0 ≤ X) (hc : c ≤ min 1 (cD / (2 * CD)) * c₄) (hJ : c₄ * m ≤ J) :
    CB * Real.exp (-J) + CD * Real.exp (-(cD * (J / (2 * CD)))) ≤ (CB + CD + X) * Real.exp (-(c * m)) := by
  have key : ∀ q : ℝ, 0 < q → min 1 (cD / (2 * CD)) ≤ q → c * m ≤ q * J := fun q hq h => by
    calc c * m ≤ q * c₄ * m := mul_le_mul_of_nonneg_right (hc.trans (mul_le_mul_of_nonneg_right h hc₄.le)) hm.le
      _ = q * (c₄ * m) := by ring
      _ ≤ q * J := mul_le_mul_of_nonneg_left hJ hq.le
  have e1 : Real.exp (-J) ≤ Real.exp (-(c * m)) := Real.exp_le_exp.2 (by linarith [key 1 one_pos (min_le_left _ _)])
  have e2 : Real.exp (-(cD * (J / (2 * CD)))) ≤ Real.exp (-(c * m)) := Real.exp_le_exp.2 (by
    have h1 := key _ (by positivity) (min_le_right 1 (cD / (2 * CD)))
    rw [show cD * (J / (2 * CD)) = cD / (2 * CD) * J by ring]; linarith)
  have e3 : 0 ≤ X * Real.exp (-(c * m)) := by positivity
  rw [add_mul, add_mul]
  linarith [mul_le_mul_of_nonneg_left e1 hCB.le, mul_le_mul_of_nonneg_left e2 hCD.le]

/-- `e^{-κm} ≤ A^{-2J}` -/
theorem num_close {A κ c₄ m : ℝ} {J : ℕ} (hA : 1 < A) (hc : 4 * c₄ * Real.log A = κ) (hJ : (J : ℝ) ≤ 2 * (c₄ * m)) : Real.exp (-(κ * m)) ≤ A ^ (-(2 * J : ℤ)) := by
  have hA0 : 0 < A := by linarith
  have e1 : A ^ (-(2 * J : ℤ)) = Real.exp (-(2 * J * Real.log A)) := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos hA0]; congr 1; push_cast; ring
  rw [e1]
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  have h2 := mul_le_mul_of_nonneg_right hJ (Real.log_pos hA).le
  rw [← hc]
  linarith

/-- the bound is trivial for small `m` -/
theorem num_small {Y c c₄ M m : ℝ} (hc : 0 < c) (hc₄ : 0 < c₄) (h : c₄ * m < M) (hY : Real.exp (c * M / c₄) ≤ Y) : 1 ≤ Y * Real.exp (-(c * m)) := by
  have h2 : 1 ≤ Real.exp (c * M / c₄) * Real.exp (-(c * m)) := by
    rw [← Real.exp_add]
    refine Real.one_le_exp ?_
    have h3 : c * m ≤ c * M / c₄ := by rw [le_div_iff₀ hc₄]; nlinarith
    linarith
  exact h2.trans (mul_le_mul_of_nonneg_right hY (Real.exp_pos _).le)

end ChargeContinuity.P7
