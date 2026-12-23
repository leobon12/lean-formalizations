import NonposCharge.Checks.S09

/-!
# Corollary 9.12 (`cor:certapprox`), part 2: the number of sequences of centers, (9.7)

For `j ≤ m` the center `z_j(x)` depends only on the integers `⌈2^{m+10} x_i⌉`, because `⌈(y-a)/q⌉ = ⌈(⌈y⌉-a)/q⌉` for integers `a` and `q ≥ 1`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Cor

variable {d : ℕ}

theorem ceil_grid (y : ℝ) (k : ℕ) :
    ⌈(y / 2 ^ (k + 1) - 1 / 2 : ℝ)⌉ = ⌈((⌈y⌉ : ℝ) / 2 ^ (k + 1) - 1 / 2 : ℝ)⌉ := by
  have h2 : (0 : ℝ) < 2 ^ (k + 1) := by positivity
  have key : ∀ (w : ℝ) (m : ℤ), w / 2 ^ (k + 1) - 1 / 2 ≤ m ↔ w ≤ ((m * 2 ^ (k + 1) + 2 ^ k : ℤ) : ℝ) := fun w m => by
    rw [sub_le_iff_le_add, div_le_iff₀ h2]
    push_cast
    rw [add_mul, show (1 / 2 : ℝ) * 2 ^ (k + 1) = 2 ^ k by rw [pow_succ]; ring]
  refine eq_of_forall_ge_iff fun m => ?_
  rw [Int.ceil_le, Int.ceil_le, key, key, Int.cast_le, Int.ceil_le]

/-- The integers `⌈2^{m+10} x_i⌉`. -/
def idx (m : ℕ) (x : Space d) : Zd d := fun i => ⌈(2 : ℝ) ^ (m + 10) * x i⌉

/-- The point of `2^{-m-10}ℤ^d` with the integers `v`. -/
def gpt (m : ℕ) (v : Zd d) : Space d := WithLp.toLp 2 fun i => (v i : ℝ) / 2 ^ (m + 10)

theorem centerAt_gpt {j m : ℕ} (h : j ≤ m) (x : Space d) : centerAt j x = centerAt j (gpt m (idx m x)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have e : ∀ s : ℝ, (2 : ℝ) ^ (((j : ℤ) : ℝ) + 9) * s = (2 ^ (j + k + 10) * s) / 2 ^ (k + 1) := fun s => by
    rw [show (((j : ℤ) : ℝ) + 9) = ((j + 9 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      show j + k + 10 = (j + 9) + (k + 1) by ring, pow_add _ (j + 9)]
    field_simp
  ext i
  rw [centerAt_apply, centerAt_apply, e, e, ceil_grid]
  congr 5
  simp only [gpt, idx]
  field_simp

/-- The integers which occur for `x ∈ C_R`. -/
def idxBox (d R m : ℕ) : Finset (Zd d) := Fintype.piFinset fun _ => Finset.Icc (-(R * 2 ^ (m + 10) : ℤ)) (R * 2 ^ (m + 10))

theorem idx_mem {R m : ℕ} {x : Space d} (hx : x ∈ cbox (0 : Space d) R) : idx m x ∈ idxBox d R m := by
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
  have h := abs_le.1 (hx i)
  simp only [PiLp.zero_apply, sub_zero] at h
  have h2 : (0 : ℝ) < 2 ^ (m + 10) := by positivity
  constructor
  · refine Int.le_ceil_iff.2 ?_
    push_cast
    nlinarith
  · refine Int.ceil_le.2 ?_
    push_cast
    nlinarith

theorem card_idxBox {R : ℕ} (hR : 1 ≤ R) (m : ℕ) : ((idxBox d R m).card : ℝ) ≤ (2 : ℝ) ^ (12 * d) * R ^ d * 2 ^ (d * m) := by
  have h1 : (idxBox d R m).card = (2 * (R * 2 ^ (m + 10)) + 1) ^ d := by
    rw [idxBox, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    congr 1
    have : ((R * 2 ^ (m + 10) : ℤ)) + 1 - -(R * 2 ^ (m + 10) : ℤ) = ((2 * (R * 2 ^ (m + 10)) + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  have h2 : 2 * (R * 2 ^ (m + 10)) + 1 ≤ 2 ^ 12 * R * 2 ^ m := by
    have h3 : 1 ≤ R * 2 ^ m := Nat.mul_pos hR (by positivity)
    calc 2 * (R * 2 ^ (m + 10)) + 1 = 2048 * (R * 2 ^ m) + 1 := by ring
      _ ≤ 4096 * (R * 2 ^ m) := by omega
      _ = _ := by ring
  rw [h1]
  calc (((2 * (R * 2 ^ (m + 10)) + 1) ^ d : ℕ) : ℝ) ≤ ((2 ^ 12 * R * 2 ^ m) ^ d : ℕ) := Nat.cast_le.2 (Nat.pow_le_pow_left h2 d)
    _ = _ := by push_cast; rw [mul_pow, mul_pow, ← pow_mul, mul_comm m d, pow_mul (2 : ℝ) 12 d]; norm_num

end NonposCharge.Proofs.Cor
