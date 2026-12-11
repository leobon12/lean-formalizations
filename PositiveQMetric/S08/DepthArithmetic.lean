import PositiveQMetric.S04.RandomCore
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic

/-!+# Summing quadratic-over-logarithm depth tails

SV-08.4, (8.3), paper text lines 1695–1701; also SV-08.8 and
SV-08.10, lines 1711–1735. All constants below are deterministic.
Monotonicity of the rate and a linear lower bound suffice for the tail sum;
no differentiation or independence between levels is needed.
-/

noncomputable section
open Finset

namespace PositiveQMetric

/-- The rate in (8.3). -/
def armDepthRate (n : ℕ) : ℝ := (n : ℝ) ^ 2 / Real.log ((n : ℝ) + 2)

theorem armDepthRate_nonneg (n : ℕ) : 0 ≤ armDepthRate n := by
  apply div_nonneg (sq_nonneg _)
  exact Real.log_nonneg (by linarith [show 0 ≤ (n : ℝ) from Nat.cast_nonneg n])

theorem armDepthRate_monotone : Monotone armDepthRate := by
  intro m n hmn
  have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hmn' : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
  have hm2 : 0 < (m : ℝ) + 2 := by positivity
  have hn2 : 0 < (n : ℝ) + 2 := by positivity
  have hlm : 0 < Real.log ((m : ℝ) + 2) := Real.log_pos (by linarith)
  have hln : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith)
  have hhalf : (1 / 2 : ℝ) ≤ Real.log ((m : ℝ) + 2) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h.trans (Real.log_le_log (by norm_num) (by linarith))
  have hlogdiff : Real.log ((n : ℝ) + 2) ≤ Real.log ((m : ℝ) + 2) +
      ((n : ℝ) - m) / ((m : ℝ) + 2) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hn2 hm2)
    rw [Real.log_div hn2.ne' hm2.ne'] at h
    have heq : ((n : ℝ) + 2) / ((m : ℝ) + 2) - 1 =
        ((n : ℝ) - m) / ((m : ℝ) + 2) := by field_simp; ring
    rw [heq] at h
    linarith
  have hfrac : (m : ℝ) ^ 2 * (((n : ℝ) - m) / ((m : ℝ) + 2)) ≤
      (m : ℝ) * ((n : ℝ) - m) := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hm2).mpr
    nlinarith [mul_nonneg hm0 (sub_nonneg.mpr hmn')]
  have hsquares : 0 ≤ (n : ℝ) ^ 2 - (m : ℝ) ^ 2 := by nlinarith
  have hprod := mul_le_mul_of_nonneg_right hhalf hsquares
  have hlogprod := mul_le_mul_of_nonneg_left hlogdiff (sq_nonneg (m : ℝ))
  unfold armDepthRate
  apply (div_le_div_iff₀ hlm hln).mpr
  nlinarith [sq_nonneg ((n : ℝ) - m)]

theorem half_nat_le_armDepthRate (n : ℕ) : (n : ℝ) / 2 ≤ armDepthRate n := by
  by_cases hn : n = 0
  · subst n
    simp [armDepthRate]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog : Real.log ((n : ℝ) + 2) ≤ (n : ℝ) + 1 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (n : ℝ) + 2)
    linarith
  unfold armDepthRate
  apply (le_div_iff₀ (Real.log_pos (by linarith : 1 < (n : ℝ) + 2))).mpr
  have hh := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (n : ℝ) by positivity)
  nlinarith [sq_nonneg ((n : ℝ) - 1)]

/-- The Gaussian/logarithmic tail summed over all later finite levels. -/
theorem armDepth_exp_tail_le {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ m N : ℕ,
      (∑ ℓ ∈ Finset.Icc m N, Real.exp (-c * armDepthRate ℓ)) ≤
        C * Real.exp (-(c / 2) * armDepthRate m) := by
  let r := Real.exp (-(c / 4))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine ⟨1 / (1 - r), div_pos one_pos (by linarith), fun m N => ?_⟩
  have hterm (ℓ : ℕ) (hℓ : ℓ ∈ Finset.Icc m N) :
      Real.exp (-c * armDepthRate ℓ) ≤
        Real.exp (-(c / 2) * armDepthRate m) * r ^ ℓ := by
    rw [show r ^ ℓ = Real.exp (-(c / 4) * (ℓ : ℝ)) by
      rw [mul_comm, Real.exp_nat_mul], ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hmono := armDepthRate_monotone (Finset.mem_Icc.mp hℓ).1
    have hlin := half_nat_le_armDepthRate ℓ
    nlinarith
  calc
    _ ≤ ∑ ℓ ∈ Finset.Icc m N,
        Real.exp (-(c / 2) * armDepthRate m) * r ^ ℓ :=
      Finset.sum_le_sum hterm
    _ = Real.exp (-(c / 2) * armDepthRate m) *
        ∑ ℓ ∈ Finset.Ico m (N + 1), r ^ ℓ := by
      have hset : Finset.Icc m N = Finset.Ico m (N + 1) := by ext ℓ; simp
      rw [hset, Finset.mul_sum]
    _ ≤ Real.exp (-(c / 2) * armDepthRate m) * (r ^ m / (1 - r)) :=
      mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hr0 hr1) (Real.exp_pos _).le
    _ ≤ Real.exp (-(c / 2) * armDepthRate m) * (1 / (1 - r)) := by
      gcongr
      exact pow_le_one₀ hr0 hr1.le
    _ = _ := by ring

/-- The exponential factor left after Cauchy–Schwarz has a finite sum.
This directly reuses the earlier random-core arithmetic. -/
theorem summable_armDepth_weight {c A : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => Real.exp (A * n - c * armDepthRate n)) := by
  simpa only [armDepthRate, mul_div_assoc] using
    (summable_goodDepth_weight (C := A) hc)

end PositiveQMetric

#print axioms PositiveQMetric.armDepthRate_monotone
#print axioms PositiveQMetric.armDepth_exp_tail_le
#print axioms PositiveQMetric.summable_armDepth_weight
