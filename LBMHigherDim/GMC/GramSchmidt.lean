import LBMHigherDim.GMC.Kernel

/-!
# The covariance Gram–Schmidt scheme: algebra (blueprint L1, Definition L1.10b)

The Gram–Schmidt functions `ψ_i = gsTest d i` of the prototype (`Prototype/GMC.lean`) are orthonormal for `B = Copy.covBil`,
up to null entries, which are `0` (`gsTest_eq_zero_or`, `covBil_gsTest_of_ne`); each seed function lies in their span up to a
`B`-null remainder (`covBil_seed_sub_proj_self`). These are the algebraic facts behind Lemma L1.10c (i) and (M3).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `[ψ_0, …, ψ_{n−1}]`. -/
theorem gsList_eq (d n : ℕ) : gsList d n = (List.range n).map (gsTest d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [gsList, ih, List.range_succ, List.map_append, List.map_singleton, ← ih]
    rfl

theorem list_sum_map_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- The Gram–Schmidt remainder `χ_n = φ_n − Σ_{i<n} B(φ_n, ψ_i) ψ_i`. -/
noncomputable def gsRes (d n : ℕ) : TestRd d :=
  gsSeed d n - ∑ i ∈ Finset.range n, Copy.covBil (gsSeed d n) (gsTest d i) • gsTest d i

theorem gsTest_eq_smul_gsRes (d n : ℕ) :
    gsTest d n = (Real.sqrt (Copy.covBil (gsRes d n) (gsRes d n)))⁻¹ • gsRes d n := by
  have e : ((gsList d n).map fun ψ => Copy.covBil (gsSeed d n) ψ • ψ).sum =
      ∑ i ∈ Finset.range n, Copy.covBil (gsSeed d n) (gsTest d i) • gsTest d i := by
    rw [gsList_eq, List.map_map]
    exact list_sum_map_range n _
  simp only [gsTest, gsStep, gsRes, e]

variable (hd : 2 ≤ d)
include hd

theorem covBil_smul_right' (c : ℝ) (φ ψ : TestRd d) : Copy.covBil φ (c • ψ) = c * Copy.covBil φ ψ := by
  rw [covBil_comm hd, covBil_smul_left hd, covBil_comm hd]

/-- Each `ψ_n` is `B`-normalized or zero. -/
theorem gsTest_eq_zero_or (n : ℕ) : Copy.covBil (gsTest d n) (gsTest d n) = 1 ∨ gsTest d n = 0 := by
  rw [gsTest_eq_smul_gsRes]
  set r := gsRes d n
  have hb := covBil_self_nonneg hd r
  rcases hb.lt_or_eq with hpos | hzero
  · left
    rw [covBil_smul_left hd, covBil_smul_right' hd, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hb,
      inv_mul_cancel₀ hpos.ne']
  · right
    rw [← hzero, Real.sqrt_zero, inv_zero, zero_smul]

theorem covBil_zero_left (φ : TestRd d) : Copy.covBil 0 φ = 0 := by
  have := covBil_smul_left hd 0 0 φ
  rwa [zero_smul, zero_mul] at this

theorem covBil_zero_right (φ : TestRd d) : Copy.covBil φ 0 = 0 := by
  rw [covBil_comm hd, covBil_zero_left hd]

/-- `B(φ, ψ_j) B(ψ_j, ψ_j) = B(φ, ψ_j)`. -/
theorem covBil_mul_self_gsTest (φ : TestRd d) (j : ℕ) :
    Copy.covBil φ (gsTest d j) * Copy.covBil (gsTest d j) (gsTest d j) = Copy.covBil φ (gsTest d j) := by
  rcases gsTest_eq_zero_or hd j with h | h
  · rw [h, mul_one]
  · rw [h, covBil_zero_right hd, zero_mul]

/-- `B` of a finite combination. -/
theorem covBil_sum_smul_left (s : Finset ℕ) (c : ℕ → ℝ) (f : ℕ → TestRd d) (ψ : TestRd d) :
    Copy.covBil (∑ i ∈ s, c i • f i) ψ = ∑ i ∈ s, c i * Copy.covBil (f i) ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [covBil_zero_left hd]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, covBil_add_left hd, covBil_smul_left hd, ih]

theorem covBil_sub_left (φ φ' ψ : TestRd d) : Copy.covBil (φ - φ') ψ = Copy.covBil φ ψ - Copy.covBil φ' ψ := by
  rw [sub_eq_add_neg, covBil_add_left hd, ← neg_one_smul ℝ φ', covBil_smul_left hd]
  ring

theorem covBil_smul_right (c : ℝ) (φ ψ : TestRd d) : Copy.covBil φ (c • ψ) = c * Copy.covBil φ ψ := by
  rw [covBil_comm hd, covBil_smul_left hd, covBil_comm hd]

/-- **Orthogonality**: `B(ψ_n, ψ_j) = 0` for `j < n` (Lemma L1.10c (i)). -/
theorem covBil_gsTest_of_lt : ∀ n, ∀ j < n, Copy.covBil (gsTest d n) (gsTest d j) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j hj
    have horth : ∀ i < n, i ≠ j → Copy.covBil (gsTest d i) (gsTest d j) = 0 := by
      intro i hi hij
      rcases lt_or_gt_of_ne hij with h | h
      · rw [covBil_comm hd]
        exact ih j hj i h
      · exact ih i hi j h
    rw [gsTest_eq_smul_gsRes, covBil_smul_left hd]
    have hres : Copy.covBil (gsRes d n) (gsTest d j) = 0 := by
      rw [gsRes, covBil_sub_left hd, covBil_sum_smul_left hd,
        Finset.sum_eq_single_of_mem j (Finset.mem_range.2 hj) fun i hi hij =>
          by rw [horth i (Finset.mem_range.1 hi) hij, mul_zero],
        covBil_mul_self_gsTest hd, sub_self]
    rw [hres, mul_zero]

theorem covBil_gsTest_of_ne {i j : ℕ} (hij : i ≠ j) : Copy.covBil (gsTest d i) (gsTest d j) = 0 := by
  rcases lt_or_gt_of_ne hij with h | h
  · rw [covBil_comm hd]
    exact covBil_gsTest_of_lt hd j i h
  · exact covBil_gsTest_of_lt hd i j h

/-- **Span**: `φ_n − Σ_{i ≤ n} B(φ_n, ψ_i) ψ_i` is `B`-null (proof of Lemma L1.10c (M3)). -/
theorem covBil_seed_sub_proj_self (n : ℕ) :
    Copy.covBil (gsSeed d n - ∑ i ∈ Finset.range (n + 1), Copy.covBil (gsSeed d n) (gsTest d i) • gsTest d i)
      (gsSeed d n - ∑ i ∈ Finset.range (n + 1), Copy.covBil (gsSeed d n) (gsTest d i) • gsTest d i) = 0 := by
  set p := gsSeed d n - ∑ i ∈ Finset.range (n + 1), Copy.covBil (gsSeed d n) (gsTest d i) • gsTest d i with hpdef
  set φ := gsSeed d n
  set r := gsRes d n with hr
  have hp : p = r - Copy.covBil φ (gsTest d n) • gsTest d n := by
    simp only [hpdef, hr, gsRes, Finset.sum_range_succ, φ]
    abel
  -- `B(φ, ψ_n) = B(r, ψ_n)`
  have hφr : Copy.covBil φ (gsTest d n) = Copy.covBil r (gsTest d n) := by
    rw [hr, gsRes, covBil_sub_left hd, covBil_sum_smul_left hd]
    rw [Finset.sum_eq_zero fun i hi => by
      rw [covBil_gsTest_of_ne hd (Nat.ne_of_lt (Finset.mem_range.1 hi)), mul_zero], sub_zero]
  have hb := covBil_self_nonneg hd r
  rcases hb.lt_or_eq with hpos | hzero
  · -- `ψ_n = b^{-1/2} r`, `B(r, ψ_n) = √b`, so `p = 0`
    have hψ : gsTest d n = (Real.sqrt (Copy.covBil r r))⁻¹ • r := gsTest_eq_smul_gsRes d n
    have hs : 0 < Real.sqrt (Copy.covBil r r) := Real.sqrt_pos.2 hpos
    have hBr : Copy.covBil r (gsTest d n) = Real.sqrt (Copy.covBil r r) := by
      rw [hψ, covBil_smul_right hd]
      field_simp
      rw [Real.sq_sqrt hb]
    have hp0 : p = 0 := by
      rw [hp, hφr, hBr, hψ, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, sub_self]
    rw [hp0, covBil_zero_left hd]
  · have hψ0 : gsTest d n = 0 := by
      rw [gsTest_eq_smul_gsRes, ← hr, ← hzero, Real.sqrt_zero, inv_zero, zero_smul]
    rw [hp, hψ0, smul_zero, sub_zero, ← hzero]

end LBMHigherDim
