import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-!
# Literal envelopes of §7

SV-07.1, paper (5.2), (7.1), text lines 1498–1506, and the deterministic
minimum argument in Lemma 7.2 (lines 1538–1548). These are results about
positive real sequences; no field, crossing, or moment estimate is assumed
by defining the envelopes.
-/

noncomputable section

namespace PositiveQMetric

/-- The real power `2^t` used in §7. -/
def pow2 (t : ℝ) : ℝ := (2 : ℝ) ^ t

theorem pow2_pos (t : ℝ) : 0 < pow2 t := Real.rpow_pos_of_pos (by norm_num) _

section PositivityPow2
open Lean Qq Mathlib.Meta.Positivity

/-- `positivity` extension: `pow2 t` is positive for every real `t`. -/
@[positivity pow2 _]
meta def evalPow2 : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(pow2 $t) =>
    assertInstancesCommute
    pure (.positive q(pow2_pos $t))
  | _, _, _ => throwError "not pow2"

end PositivityPow2

@[simp] theorem pow2_zero : pow2 0 = 1 := by simp [pow2]

theorem pow2_add (s t : ℝ) : pow2 (s + t) = pow2 s * pow2 t :=
  Real.rpow_add (by norm_num) _ _

theorem pow2_mono : Monotone pow2 := by
  intro s t h
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

/-- The literal crossing envelope (5.2), including the zeroth term. -/
def crossingEnvelope (c : ℕ → ℝ) (a : ℝ) (n : ℕ) : ℝ :=
  (Finset.range (n + 1)).inf' (by simp) (fun j => c j * pow2 (-a * (n - j : ℕ)))

/-- The running ratio in (7.1), including the entry one. -/
def recordRatio (A C : ℕ → ℝ) (n : ℕ) : ℝ :=
  max 1 ((Finset.range (n + 1)).sup' (by simp) (fun j => A j / C j))

/-- The combined envelope (7.1), distinct from the older point envelope. -/
def combinedEnvelope (A C : ℕ → ℝ) (n : ℕ) : ℝ := recordRatio A C n * C n

theorem crossingEnvelope_le_term (c : ℕ → ℝ) (a : ℝ) {n j : ℕ} (hj : j ≤ n) :
    crossingEnvelope c a n ≤ c j * pow2 (-a * (n - j : ℕ)) :=
  Finset.inf'_le _ (Finset.mem_range.mpr (by omega))

theorem crossingEnvelope_le (c : ℕ → ℝ) (a : ℝ) (n : ℕ) :
    crossingEnvelope c a n ≤ c n := by
  simpa using crossingEnvelope_le_term c a (le_refl n)

theorem crossingEnvelope_attained (c : ℕ → ℝ) (a : ℝ) (n : ℕ) :
    ∃ j ≤ n, crossingEnvelope c a n = c j * pow2 (-a * (n - j : ℕ)) := by
  obtain ⟨j, hj, heq⟩ := Finset.exists_mem_eq_inf'
    (s := Finset.range (n + 1)) (by simp) (fun j => c j * pow2 (-a * (n - j : ℕ)))
  exact ⟨j, by simpa using hj, heq⟩

theorem crossingEnvelope_pos {c : ℕ → ℝ} (hc : ∀ n, 0 < c n) (a : ℝ) (n : ℕ) :
    0 < crossingEnvelope c a n := by
  obtain ⟨j, _, hj⟩ := crossingEnvelope_attained c a n
  rw [hj]
  exact mul_pos (hc j) (pow2_pos _)

theorem one_le_recordRatio (A C : ℕ → ℝ) (n : ℕ) : 1 ≤ recordRatio A C n :=
  le_max_left _ _

theorem recordRatio_pos (A C : ℕ → ℝ) (n : ℕ) : 0 < recordRatio A C n :=
  lt_of_lt_of_le zero_lt_one (one_le_recordRatio A C n)

theorem ratio_le_recordRatio (A C : ℕ → ℝ) {n j : ℕ} (hj : j ≤ n) :
    A j / C j ≤ recordRatio A C n := by
  exact (Finset.le_sup' (fun j => A j / C j)
    (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)

theorem recordRatio_monotone (A C : ℕ → ℝ) : Monotone (recordRatio A C) := by
  intro n m hnm
  apply max_le (one_le_recordRatio A C m)
  apply Finset.sup'_le
  intro j hj
  exact ratio_le_recordRatio A C (by simp only [Finset.mem_range] at hj; omega)

theorem combinedEnvelope_pos {A C : ℕ → ℝ} (hC : ∀ n, 0 < C n) (n : ℕ) :
    0 < combinedEnvelope A C n := mul_pos (recordRatio_pos A C n) (hC n)

theorem pointMoment_le_combinedEnvelope {A C : ℕ → ℝ} (hC : ∀ n, 0 < C n) (n : ℕ) :
    A n ≤ combinedEnvelope A C n := by
  exact (div_le_iff₀ (hC n)).mp (ratio_le_recordRatio A C (le_refl n))

theorem crossingEnvelope_shift_le (c : ℕ → ℝ) (a : ℝ) (t k : ℕ) :
    crossingEnvelope c a (t + k) ≤ crossingEnvelope c a t * pow2 (-a * (k : ℝ)) := by
  obtain ⟨i, hi, heq⟩ := crossingEnvelope_attained c a t
  calc
    crossingEnvelope c a (t + k) ≤ c i * pow2 (-a * (t + k - i : ℕ)) :=
      crossingEnvelope_le_term c a (by omega)
    _ = crossingEnvelope c a t * pow2 (-a * (k : ℝ)) := by
      rw [heq, show t + k - i = (t - i) + k by omega, Nat.cast_add]
      rw [mul_add, pow2_add]
      ring

/-- Every minimizing index is a contact, with no tie-breaking convention. -/
theorem minimizing_index_is_contact {c : ℕ → ℝ} {a : ℝ} {n j : ℕ} (hj : j ≤ n)
    (hmin : crossingEnvelope c a n = c j * pow2 (-a * (n - j : ℕ))) :
    crossingEnvelope c a j = c j := by
  apply le_antisymm (crossingEnvelope_le c a j)
  have hs := crossingEnvelope_shift_le c a j (n - j)
  rw [Nat.add_sub_of_le hj, hmin] at hs
  exact (mul_le_mul_iff_left₀ (pow2_pos _)).mp hs

theorem minimizing_index_factorization {c : ℕ → ℝ} {a : ℝ} {n j : ℕ} (hj : j ≤ n)
    (hmin : crossingEnvelope c a n = c j * pow2 (-a * (n - j : ℕ))) :
    crossingEnvelope c a n = crossingEnvelope c a j * pow2 (-a * (n - j : ℕ)) := by
  rw [minimizing_index_is_contact hj hmin]
  exact hmin

end PositiveQMetric
