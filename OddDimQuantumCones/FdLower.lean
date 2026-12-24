import OddDimQuantumCones.FdChain

/-!
# The lower bound for the `m`-th difference of the kernel `K_d`, `d = 2m+1`

`∫ |Δ_r^m K_d|² ≥ c r^{2m} log (1/r)`, from the lower bound `q_d^{(m-1)}(x) ≥ c x^{-1/2}` near `0`. Used for Proposition 7.2 (ii).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology

namespace OddDimQuantumCones.Fd

open OddDimQuantumCones.Kd

lemma chain_top_ge {m : ℕ} (hm : 1 ≤ m) {c u₀ : ℝ}
    (hlow : ∀ x ∈ Ioc 0 u₀, c * x ^ (-(1 / 2 : ℝ)) ≤ qdD (2 * m + 1) (m - 1) x) :
    ∀ x ∈ Ioc 0 u₀, c * x ^ (-(1 / 2 : ℝ)) ≤ chain m m x := by
  intro x hx
  have e : chain m m = (Ioi 0).indicator (qdD (2 * m + 1) (m - 1)) := by
    cases m with
    | zero => omega
    | succ n => rfl
  rw [e, indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx.1)]
  exact hlow x hx

/-- The choice of the range of `r`. -/
lemma small_step {M u₀ r : ℝ} (hM : 0 < M) (hu₀ : 0 < u₀) (hr : 0 < r) (hr2 : r ≤ 1 / 2) (hr0 : r ≤ (u₀ / M) ^ 2) :
    M * r ≤ u₀ * r ^ (1 / 2 : ℝ) ∧ M * r < u₀ := by
  rw [← Real.sqrt_eq_rpow]
  have hs0 : 0 < √r := Real.sqrt_pos.2 hr
  have hs1 : √r < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
  have hsu : √r ≤ u₀ / M := Real.sqrt_le_iff.2 ⟨by positivity, hr0⟩
  rw [le_div_iff₀ hM] at hsu
  have h1 : M * r ≤ u₀ * √r := by
    calc M * r = √r * M * √r := by rw [mul_comm (√r) M, mul_assoc, Real.mul_self_sqrt hr.le]
      _ ≤ u₀ * √r := mul_le_mul_of_nonneg_right hsu hs0.le
  exact ⟨h1, h1.trans_lt (mul_lt_of_lt_one_right hu₀ hs1)⟩

/-- **Lower bound for the kernel.** -/
theorem integral_sq_chain_ge {m : ℕ} (hm : 1 ≤ m) : ∃ c r₀ : ℝ, 0 < c ∧ 0 < r₀ ∧ r₀ ≤ 1 / 2 ∧
    ∀ r : ℝ, 0 < r → r ≤ r₀ →
      c * (r ^ (2 * m) * Real.log (1 / r)) ≤ ∫ x, ((fwdDiff r)^[m] (chain m 0) x) ^ 2 := by
  obtain ⟨c, u₀, hc, hu₀, hlow⟩ := qdD_lower hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hpos : 0 < (u₀ / m) ^ 2 := pow_pos (div_pos hu₀ hm0) 2
  refine ⟨c ^ 2 / 2, min (1 / 2) ((u₀ / m) ^ 2), half_pos (pow_pos hc 2), lt_min (by norm_num) hpos,
    min_le_left _ _, fun r hr hr0 => ?_⟩
  have hr2 : r ≤ 1 / 2 := hr0.trans (min_le_left _ _)
  obtain ⟨h1, h2⟩ := small_step hm0 hu₀ hr hr2 (hr0.trans (min_le_right _ _))
  exact integral_sq_iter_ge (F := chain m) hm (fun i hi => isPrim_chain hi) hc hr h1 h2 (chain_top_ge hm hlow)
    (integrable_sq_iter_chain hm le_rfl hr hr2)

end OddDimQuantumCones.Fd
