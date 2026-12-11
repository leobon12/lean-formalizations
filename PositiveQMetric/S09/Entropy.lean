import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-!
# The entropy-square summation in §9

SV-09.11, paper p. 35, text lines 1862–1872 (the estimate between
(9.7) and Proposition 9.3). The logarithmic estimate reuses survey R3,
`Real.abs_log_mul_self_rpow_lt`, at exponent `1/2`.

The blueprint's Lean sketch explicitly requires nonnegative increments.
`subset_entropy_square_counterexample` shows why that hypothesis is
necessary, already for one index with `C = δ = B = P = 1`. The summation
below retains this hypothesis, which is implicit in the step's prose.
-/

namespace PositiveQMetric

/-- The sign hypothesis in SV-09.11 is necessary, even on a singleton.
For every proposed constant, the one-sided entropy bound holds while
the proposed square estimate fails. -/
theorem subset_entropy_square_counterexample (C' : ℝ) :
    ∃ d : ℝ, d ≤ 1 * 1 * (1 + Real.log (1 / 1)) ∧
      ¬ d ^ 2 ≤ C' * 1 * 1 * (1 + (1 : ℝ) ^ 2) := by
  refine ⟨-(|C'| + 2), ?_, ?_⟩
  · simp only [one_div_one, Real.log_one, add_zero, mul_one]
    have := abs_nonneg C'
    linarith
  · simp only [mul_one, one_pow, neg_sq]
    have h₀ := abs_nonneg C'
    have h₁ := le_abs_self C'
    have h₂ := sq_nonneg |C'|
    nlinarith

/-- R3 at exponent `1/2`, in the form needed for SV-09.11.
Only positive arguments occur, so this does not use the totalized value
of the logarithm or division at zero. -/
theorem mul_log_div_sq_le {x δ : ℝ} (hx : 0 < x) (hxδ : x ≤ δ) :
    x * Real.log (δ / x) ^ 2 ≤ 4 * δ := by
  have hδ : 0 < δ := hx.trans_le hxδ
  have hy : 0 < x / δ := div_pos hx hδ
  have hy1 : x / δ ≤ 1 := (div_le_one hδ).mpr hxδ
  have h := Real.abs_log_mul_self_rpow_lt (x / δ) (1 / 2) hy hy1 (by norm_num)
  rw [← Real.sqrt_eq_rpow] at h
  norm_num only [one_div, inv_div, mul_one, div_one, inv_one] at h
  have hs : |Real.log (x / δ) * Real.sqrt (x / δ)| ^ 2 ≤ (2 : ℝ) ^ 2 :=
    (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr h.le
  rw [sq_abs, mul_pow, Real.sq_sqrt hy.le] at hs
  have hlog : Real.log (δ / x) = -Real.log (x / δ) := by
    rw [Real.log_div hδ.ne' hx.ne', Real.log_div hx.ne' hδ.ne']
    ring
  calc
    x * Real.log (δ / x) ^ 2 = δ * ((x / δ) * Real.log (x / δ) ^ 2) := by
      rw [hlog, neg_sq]
      field_simp
    _ ≤ δ * 4 := by nlinarith [mul_le_mul_of_nonneg_left hs hδ.le]
    _ = 4 * δ := by ring

/-- The pointwise square estimate for SV-09.11, with its necessary
nonnegativity hypothesis and the zero case stated separately. No sign
assumption on `C` is needed. -/
theorem subset_entropy_sq_le {x δ P d C : ℝ}
    (hx : 0 ≤ x) (hxδ : x ≤ δ) (hd : 0 ≤ d)
    (hzero : x = 0 → d = 0)
    (hbound : 0 < x → d ≤ C * x * (P + Real.log (δ / x))) :
    d ^ 2 ≤ 8 * C ^ 2 * δ * x * (1 + P ^ 2) := by
  by_cases hxzero : x = 0
  · simp only [hzero hxzero, hxzero, zero_pow (by decide : 2 ≠ 0),
      mul_zero, zero_mul, le_refl]
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hxzero)
  have hδ : 0 < δ := hxpos.trans_le hxδ
  have hlog := mul_log_div_sq_le hxpos hxδ
  have hx2 : x ^ 2 ≤ δ * x := by nlinarith
  have hP := mul_le_mul_of_nonneg_right hx2 (sq_nonneg P)
  have hL : x ^ 2 * Real.log (δ / x) ^ 2 ≤ 4 * δ * x := by
    nlinarith [mul_le_mul_of_nonneg_left hlog hx]
  have hsum := mul_le_mul_of_nonneg_left
    (add_sq_le (a := P) (b := Real.log (δ / x))) (sq_nonneg x)
  have hterm : (x * (P + Real.log (δ / x))) ^ 2 ≤
      8 * δ * x * (1 + P ^ 2) := by
    nlinarith [mul_nonneg (mul_nonneg hδ.le hx) (sq_nonneg P)]
  calc
    d ^ 2 ≤ (C * x * (P + Real.log (δ / x))) ^ 2 :=
      (sq_le_sq₀ hd (hd.trans (hbound hxpos))).mpr (hbound hxpos)
    _ = C ^ 2 * (x * (P + Real.log (δ / x))) ^ 2 := by ring
    _ ≤ C ^ 2 * (8 * δ * x * (1 + P ^ 2)) :=
      mul_le_mul_of_nonneg_left hterm (sq_nonneg C)
    _ = 8 * C ^ 2 * δ * x * (1 + P ^ 2) := by ring

/-- SV-09.11 with an arbitrary common upper bound for the `P` values.
This version includes empty finite index sets. -/
theorem sum_sq_subset_entropy_le_of_upperBound {ι : Type*} (s : Finset ι)
    (x P d : ι → ℝ) {δ B C M : ℝ}
    (hδ : 0 < δ) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hxδ : ∀ i ∈ s, x i ≤ δ) (hB : ∑ i ∈ s, x i ≤ B)
    (hP : ∀ i ∈ s, 1 ≤ P i) (hM : ∀ i ∈ s, P i ≤ M)
    (hd : ∀ i ∈ s, 0 ≤ d i)
    (hzero : ∀ i ∈ s, x i = 0 → d i = 0)
    (hbound : ∀ i ∈ s, 0 < x i →
      d i ≤ C * x i * (P i + Real.log (δ / x i))) :
    ∑ i ∈ s, d i ^ 2 ≤ 8 * C ^ 2 * B * δ * (1 + M ^ 2) := by
  have hpoint : ∀ i ∈ s,
      d i ^ 2 ≤ (8 * C ^ 2 * δ * (1 + M ^ 2)) * x i := by
    intro i hi
    have hx0 : 0 ≤ x i := hx i hi
    have hP0 : 0 ≤ P i := le_trans (by norm_num) (hP i hi)
    have hM0 : 0 ≤ M := hP0.trans (hM i hi)
    have hsq : P i ^ 2 ≤ M ^ 2 := (sq_le_sq₀ hP0 hM0).mpr (hM i hi)
    calc
      d i ^ 2 ≤ 8 * C ^ 2 * δ * x i * (1 + P i ^ 2) :=
        subset_entropy_sq_le (hx i hi) (hxδ i hi) (hd i hi)
          (hzero i hi) (hbound i hi)
      _ ≤ 8 * C ^ 2 * δ * x i * (1 + M ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (8 * C ^ 2 * δ * (1 + M ^ 2)) * x i := by ring
  calc
    ∑ i ∈ s, d i ^ 2 ≤ ∑ i ∈ s, (8 * C ^ 2 * δ * (1 + M ^ 2)) * x i :=
      Finset.sum_le_sum hpoint
    _ = (8 * C ^ 2 * δ * (1 + M ^ 2)) * ∑ i ∈ s, x i := by
      rw [Finset.mul_sum]
    _ ≤ (8 * C ^ 2 * δ * (1 + M ^ 2)) * B :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    _ = 8 * C ^ 2 * B * δ * (1 + M ^ 2) := by ring

/-- SV-09.11, with the literal finite maximum. Its constant
`C' = 8 * C ^ 2` depends only on `C`. The maximum requires a nonempty
index set; the preceding upper-bound formulation covers the empty case. -/
theorem sum_sq_subset_entropy_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (x P d : ι → ℝ) {δ B C : ℝ}
    (hδ : 0 < δ) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hxδ : ∀ i ∈ s, x i ≤ δ) (hB : ∑ i ∈ s, x i ≤ B)
    (hP : ∀ i ∈ s, 1 ≤ P i) (hd : ∀ i ∈ s, 0 ≤ d i)
    (hzero : ∀ i ∈ s, x i = 0 → d i = 0)
    (hbound : ∀ i ∈ s, 0 < x i →
      d i ≤ C * x i * (P i + Real.log (δ / x i))) :
    ∑ i ∈ s, d i ^ 2 ≤ 8 * C ^ 2 * B * δ * (1 + (s.sup' hs P) ^ 2) := by
  exact sum_sq_subset_entropy_le_of_upperBound s x P d hδ hx hxδ hB hP
    (fun i hi => Finset.le_sup' P hi) hd hzero hbound

/-- The value zero in SV-09.11 is the continuous extension of the
entropy expression. The branch at zero is literal and does not rely on
the totalized values of division or logarithm there. -/
theorem continuousAt_subset_entropy_zero_extension {δ : ℝ} (hδ : 0 < δ) (P : ℝ) :
    ContinuousAt (fun x : ℝ =>
      if x = 0 then 0 else x * (P + Real.log (δ / x))) 0 := by
  have heq : (fun x : ℝ => if x = 0 then 0 else x * (P + Real.log (δ / x))) =
      (fun x : ℝ => x * (P + Real.log δ) - x * Real.log x) := by
    funext x
    split_ifs with hx
    · simp only [hx, zero_mul, sub_zero]
    · rw [Real.log_div hδ.ne' hx]
      ring
  rw [heq]
  exact ((continuous_id.mul continuous_const).sub Real.continuous_mul_log).continuousAt

end PositiveQMetric

#print axioms PositiveQMetric.subset_entropy_square_counterexample
#print axioms PositiveQMetric.subset_entropy_sq_le
#print axioms PositiveQMetric.sum_sq_subset_entropy_le
