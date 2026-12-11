import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# SV-07.8, part 2: the geometric series behind tame attachment

Paper Lemma 7.2 (tame attachment clause, text lines 1553–1556) re-running
Lemma 5.5 (text lines 1300–1320). Once the barrier, the deterministic
center events and the tube oscillation bound every chain supremum by
`H_m(z) + α(k-m) log 2 + u + a₀m + γk`, the chain of SV-07.8 part 1 sums to
`C/(1-e^{-d₀}) e^{ξu} exp(-(ξQ log 2)m + (ε log 2 + ξγ + 2ξa₀)m)` with the
strictly positive relative rate `d₀ = (ξ(Q-α) - ε) log 2 - ξγ`.
Pure real arithmetic.
-/

noncomputable section
open Finset

namespace PositiveQMetric

/-- Partial geometric sums of `exp(-d₀ j)` are bounded by `(1-e^{-d₀})⁻¹`. -/
theorem sum_exp_neg_le {d0 : ℝ} (hd0 : 0 < d0) (N : ℕ) :
    ∑ j ∈ range N, Real.exp (-d0 * j) ≤ (1 - Real.exp (-d0))⁻¹ := by
  have hr0 : 0 ≤ Real.exp (-d0) := (Real.exp_pos _).le
  have hr1 : Real.exp (-d0) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs := summable_geometric_of_lt_one hr0 hr1
  have heq : ∀ j : ℕ, Real.exp (-d0 * j) = Real.exp (-d0) ^ j := by
    intro j; rw [← Real.exp_nat_mul]; ring_nf
  simp_rw [heq]
  rw [← tsum_geometric_of_lt_one hr0 hr1]
  exact hs.sum_le_tsum _ (fun j _ => pow_nonneg hr0 j)

/-- **The tame-attachment series.** -/
theorem tame_chain_sum_le {ξ Q α ε γ a0 u Hz C : ℝ} {m n : ℕ} (hmn : m ≤ n)
    (hξ : 0 < ξ) (hC : 0 ≤ C)
    (hd0 : 0 < (ξ*(Q-α) - ε) * Real.log 2 - ξ*γ)
    (hHz : Hz ≤ a0 * m) (S : ℕ → ℝ)
    (hS : ∀ k ∈ Finset.Icc m n,
      S k ≤ Hz + α*((k-m : ℕ) : ℝ)*Real.log 2 + u + a0*m + γ*k) :
    C * (∑ k ∈ Finset.Ico m n, (2:ℝ)^(-(ξ*Q-ε)*k) * Real.exp (ξ * S k) +
        (2:ℝ)^(-(ξ*Q-ε)*n) * Real.exp (ξ * S n)) ≤
      C / (1 - Real.exp (-((ξ*(Q-α) - ε) * Real.log 2 - ξ*γ))) * Real.exp (ξ*u) *
        Real.exp (-(ξ*Q*Real.log 2)*m + (ε*Real.log 2 + ξ*γ + 2*ξ*a0)*m) := by
  set d0 : ℝ := (ξ*(Q-α) - ε) * Real.log 2 - ξ*γ with hd0def
  set Em : ℝ := Real.exp (-(ξ*Q*Real.log 2)*m + (ε*Real.log 2 + ξ*γ + 2*ξ*a0)*m) with hEm
  set f : ℕ → ℝ := fun k => (2:ℝ)^(-(ξ*Q-ε)*k) * Real.exp (ξ * S k) with hf
  have hsum : (∑ k ∈ Finset.Ico m n, f k) + f n = ∑ j ∈ range (n - m + 1), f (m + j) := by
    rw [← Finset.sum_Ico_succ_top hmn, Finset.sum_Ico_eq_sum_range,
      show n + 1 - m = n - m + 1 by omega]
  have hterm : ∀ j ∈ range (n - m + 1),
      f (m + j) ≤ Real.exp (ξ*u) * Em * Real.exp (-d0 * j) := by
    intro j hj
    have hjn : m + j ≤ n := by have := Finset.mem_range.mp hj; omega
    have hk : m + j ∈ Finset.Icc m n := Finset.mem_Icc.mpr ⟨by omega, hjn⟩
    have hSk := hS (m + j) hk
    have hsub : ((m + j - m : ℕ) : ℝ) = j := by rw [Nat.add_sub_cancel_left]
    rw [hsub] at hSk
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h2 : (2:ℝ)^(-(ξ*Q-ε)*((m + j : ℕ) : ℝ)) =
        Real.exp (-(ξ*Q-ε)*((m + j : ℕ) : ℝ) * Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]; ring_nf
    simp only [hf]
    rw [h2, ← Real.exp_add, hEm, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hξS := mul_le_mul_of_nonneg_left hSk hξ.le
    have hξH := mul_le_mul_of_nonneg_left hHz hξ.le
    push_cast at hξS ⊢
    rw [hd0def]
    nlinarith [hξS, hξH]
  have hgeo := sum_exp_neg_le (show 0 < d0 from hd0) (n - m + 1)
  have hd1 : 0 < 1 - Real.exp (-d0) := by
    have : Real.exp (-d0) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  calc C * (∑ k ∈ Finset.Ico m n, f k + f n)
      = C * ∑ j ∈ range (n - m + 1), f (m + j) := by rw [hsum]
    _ ≤ C * ∑ j ∈ range (n - m + 1), Real.exp (ξ*u) * Em * Real.exp (-d0 * j) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hC
    _ = C * (Real.exp (ξ*u) * Em) * ∑ j ∈ range (n - m + 1), Real.exp (-d0 * j) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ C * (Real.exp (ξ*u) * Em) * (1 - Real.exp (-d0))⁻¹ :=
        mul_le_mul_of_nonneg_left hgeo (by positivity)
    _ = _ := by rw [div_eq_mul_inv]; ring

end PositiveQMetric

#print axioms PositiveQMetric.tame_chain_sum_le
