import NonposCharge.Proofs.S16PolExp
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Lemma 5.5 (`lem:Mtail`): numerical lemmas on `exp{-c k²/log(k+2)}`
-/

set_option autoImplicit false
noncomputable section
open Filter Topology Set

namespace NonposCharge.Proofs.S05Mta

theorem log_pos' (k : ℕ) : 1 / 2 ≤ Real.log ((k : ℝ) + 2) := by
  have h1 : Real.log 2 ≤ Real.log ((k : ℝ) + 2) := Real.log_le_log two_pos (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  linarith [Real.log_two_gt_d9]

theorem tail_eq (c : ℝ) (k : ℕ) : -c * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2) = -(c * ((k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2))) := by ring

theorem gauge_le (k : ℕ) : (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2) ≤ 2 * (k : ℝ) ^ 2 := by
  have h := log_pos' k
  rw [div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg (k : ℝ)]

theorem gauge_mono {m k : ℕ} (h : m ≤ k) : (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2) ≤ (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2) := by
  have h1 := log_pos' m
  have h2 := log_pos' k
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have hmk : (m : ℝ) ≤ k := by exact_mod_cast h
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have h3 : Real.log ((k : ℝ) + 2) ≤ Real.log ((m : ℝ) + 2) + (k - m) / (m + 2) := by
    have h4 := Real.log_le_sub_one_of_pos (show 0 < ((k : ℝ) + 2) / (m + 2) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h4
    have h5 : ((k : ℝ) + 2) / (m + 2) - 1 = (k - m) / (m + 2) := by field_simp; ring
    linarith
  have h6 : (m : ℝ) ^ 2 * ((k - m) / (m + 2)) ≤ m * (k - m) := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hm (sub_nonneg.2 hmk)]
  have h7 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (m : ℝ))
  have h8 : (m : ℝ) * (k - m) ≤ (k ^ 2 - m ^ 2) * Real.log ((m : ℝ) + 2) := by
    have h9 : (0 : ℝ) ≤ k ^ 2 - m ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 h9, sq_nonneg ((k : ℝ) - m)]
  nlinarith

/-- `e^{qk}` is absorbed. -/
theorem absorb {c : ℝ} (hc : 0 < c) {C q : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q) : ∃ C' : ℝ, 0 < C' ∧ ∀ k : ℕ,
    C * Real.exp (q * k) * Real.exp (-c * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2)) ≤ C' * Real.exp (-(c / 2) * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2)) := by
  have hs := summable_exp_log (half_pos hc) C q
  have h0 : ∀ n : ℕ, 0 ≤ Real.exp (q * (n + 1)) * (C * Real.exp (-(c / 2) * (n : ℝ) ^ 2 / Real.log (n + 2))) := fun n => by positivity
  refine ⟨1 + ∑' n : ℕ, Real.exp (q * (n + 1)) * (C * Real.exp (-(c / 2) * (n : ℝ) ^ 2 / Real.log (n + 2))),
    add_pos_of_pos_of_nonneg one_pos (tsum_nonneg h0), fun k => ?_⟩
  have h1 := hs.le_tsum k fun j _ => h0 j
  have h2 : Real.exp (-c * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2)) =
      Real.exp (-(c / 2) * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2)) * Real.exp (-(c / 2) * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h2, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h3 : Real.exp (q * k) ≤ Real.exp (q * (k + 1)) := Real.exp_le_exp.2 (by nlinarith)
  have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ C * Real.exp (-(c / 2) * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2)))
  linarith

/-- The tails can be summed. -/
theorem sum_tail {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧ ∀ m N : ℕ,
    ∑ k ∈ Finset.Icc m N, Real.exp (-c * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2)) ≤ C * Real.exp (-(c / 2) * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2)) := by
  have hs := summable_exp_log (half_pos hc) 1 0
  simp only [zero_mul, Real.exp_zero, one_mul] at hs
  refine ⟨1 + ∑' n : ℕ, Real.exp (-(c / 2) * (n : ℝ) ^ 2 / Real.log (n + 2)),
    add_pos_of_pos_of_nonneg one_pos (tsum_nonneg fun _ => (Real.exp_pos _).le), fun m N => ?_⟩
  have h1 : ∀ k ∈ Finset.Icc m N, Real.exp (-c * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2)) ≤
      Real.exp (-(c / 2) * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2)) * Real.exp (-(c / 2) * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2)) := fun k hk => by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [tail_eq, tail_eq, tail_eq]
    nlinarith [mul_le_mul_of_nonneg_left (gauge_mono (Finset.mem_Icc.1 hk).1) hc.le]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  linarith [hs.sum_le_tsum (Finset.Icc m N) fun _ _ => (Real.exp_pos _).le]

theorem one_le_tail {c : ℝ} (hc : 0 < c) {k k₀ : ℕ} (hk : k ≤ k₀) :
    1 ≤ Real.exp (c * (2 * (k₀ : ℝ) ^ 2)) * Real.exp (-c * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2)) := by
  rw [← Real.exp_add, tail_eq]
  refine Real.one_le_exp ?_
  have h1 : (k : ℝ) ≤ k₀ := by exact_mod_cast hk
  have h2 : (k : ℝ) ^ 2 ≤ (k₀ : ℝ) ^ 2 := pow_le_pow_left₀ k.cast_nonneg h1 2
  nlinarith [mul_le_mul_of_nonneg_left (gauge_le k) hc.le, mul_le_mul_of_nonneg_left h2 hc.le]

theorem sq_tail_le {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Real.exp (-c * (k : ℝ) ^ 2) ≤ Real.exp (-(c / 2) * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2)) := by
  refine Real.exp_le_exp.2 ?_
  rw [tail_eq]
  nlinarith [mul_le_mul_of_nonneg_left (gauge_le k) hc.le]

end NonposCharge.Proofs.S05Mta
