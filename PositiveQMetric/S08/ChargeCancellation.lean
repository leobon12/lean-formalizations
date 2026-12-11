import PositiveQMetric.S07.Envelopes
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic

/-!+# Cancel centre weights before selecting an arm level

SV-08.6, proof of Proposition 8.2, paper text lines 1702–1710.
The same positive centre factor occurs in both charges. The terminal
`X_N` factor cancels by the same algebra as the nonterminal `H_ℓ` factor.
The running ratio `R_N` is retained; bounded comparison from §10 is not used.
-/

noncomputable section
open Finset

namespace PositiveQMetric

/-- The exact §7 running ratio supplies the upper/lower charge comparison. -/
theorem upperCharge_le_recordRatio_mul_lower
    {A C : ℕ → ℝ} {N j : ℕ} (hj : j ≤ N)
    {u l v w : ℝ} (hv : 0 ≤ v) (hl : 0 < l)
    (hu : u ≤ v * combinedEnvelope A C j * w)
    (hlower : w * C j ≤ l) :
    u ≤ v * recordRatio A C N * l := by
  have hR := recordRatio_monotone A C hj
  have hR0 := (recordRatio_pos A C j).le
  calc
    u ≤ v * combinedEnvelope A C j * w := hu
    _ = v * recordRatio A C j * (w * C j) := by unfold combinedEnvelope; ring
    _ ≤ v * recordRatio A C j * l :=
      mul_le_mul_of_nonneg_left hlower (mul_nonneg hv hR0)
    _ ≤ v * recordRatio A C N * l :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR hv) hl.le

/-- Cancellation stated as a ratio, with no estimate on the random centre value. -/
theorem centreWeight_ratio_cancel {u l v w : ℝ} (hl : 0 < l) (hw : 0 < w)
    (h : u ≤ v * l) : (w * u) / (w * l) ≤ v := by
  rw [mul_div_mul_left _ _ hw.ne']
  exact (div_le_iff₀ hl).mpr h

/-- Shifted polynomial times exponential summability, reused in the tail bound. -/
theorem summable_shifted_polynomial_exp (k : ℕ) {β : ℝ} (hβ : 0 < β) :
    Summable (fun n : ℕ => (1 + (n : ℝ)) ^ k * Real.exp (-β * n)) := by
  have hs := (Real.summable_pow_mul_exp_neg_nat_mul k hβ).comp_injective
    (fun a b h => Nat.succ.inj h)
  apply (hs.mul_right (Real.exp β)).congr
  intro n
  simp only [Function.comp_apply, Nat.cast_succ]
  rw [mul_assoc, ← Real.exp_add]
  congr 2 <;> ring

/-- Every fixed polynomial overlap can be absorbed in half of the exponential
decay. Constants are uniform in both the starting depth and the cutoff. -/
theorem polynomial_exp_tail_le (k : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ m N : ℕ,
      (∑ ℓ ∈ Finset.Icc m N, (1 + (ℓ : ℝ)) ^ k * Real.exp (-α * ℓ)) ≤
        C * Real.exp (-(α / 2) * m) := by
  let β := α / 2
  have hβ : 0 < β := by dsimp [β]; linarith
  let f : ℕ → ℝ := fun n => (1 + (n : ℝ)) ^ k * Real.exp (-β * n)
  have hf : Summable f := summable_shifted_polynomial_exp k hβ
  let S := 1 + ∑' n, f n
  have hS : 0 < S := by
    have hnonneg : 0 ≤ ∑' n, f n := tsum_nonneg (fun n => by dsimp [f]; positivity)
    dsimp [S]
    linarith
  let r := Real.exp (-β)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine ⟨S / (1 - r), div_pos hS (by linarith), fun m N => ?_⟩
  have hterm (ℓ : ℕ) : (1 + (ℓ : ℝ)) ^ k * Real.exp (-α * ℓ) ≤ S * r ^ ℓ := by
    have hb : f ℓ ≤ S := (hf.le_tsum ℓ (fun n _ => by dsimp [f]; positivity)).trans
      (by dsimp [S]; linarith)
    have heq : Real.exp (-α * (ℓ : ℝ)) =
        Real.exp (-β * ℓ) * r ^ ℓ := by
      rw [show r ^ ℓ = Real.exp (-β * (ℓ : ℝ)) by rw [mul_comm, Real.exp_nat_mul]]
      rw [← Real.exp_add]
      congr 1
      dsimp [β]
      ring
    rw [heq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb (pow_nonneg hr0 ℓ)
  calc
    _ ≤ ∑ ℓ ∈ Finset.Icc m N, S * r ^ ℓ := Finset.sum_le_sum fun ℓ _ => hterm ℓ
    _ = S * ∑ ℓ ∈ Finset.Ico m (N + 1), r ^ ℓ := by
      have hset : Finset.Icc m N = Finset.Ico m (N + 1) := by ext ℓ; simp
      rw [hset, Finset.mul_sum]
    _ ≤ S * (r ^ m / (1 - r)) :=
      mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hr0 hr1) hS.le
    _ = S / (1 - r) * Real.exp (-β * m) := by
      rw [show r ^ m = Real.exp (-β * (m : ℝ)) by rw [mul_comm, Real.exp_nat_mul]]
      ring

end PositiveQMetric

#print axioms PositiveQMetric.upperCharge_le_recordRatio_mul_lower
#print axioms PositiveQMetric.polynomial_exp_tail_le
