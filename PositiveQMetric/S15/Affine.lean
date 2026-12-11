import Mathlib

/-!
# Affine span recurrences

SV-15.14 and SV-15.16, Lemma 13.14, paper text lines 3429–3441 and
3464–3467.  These scalar lemmas retain the factor `1 - q` in the exact
finite iteration.  Scale indices are integers, increasing inward; there is
no implicit infinite initial envelope.
-/

noncomputable section

namespace PositiveQMetric.S15

/-- The shortcut coefficient of Lemma 13.14 is strictly between zero and one. -/
theorem shortcut_coefficient {ε : ℝ} (hε : 0 < ε) :
    0 < ε / (1 + ε) ∧ ε / (1 + ε) < 1 := by
  constructor
  · positivity
  · apply (div_lt_one (by positivity : 0 < 1 + ε)).mpr
    linarith

/-- SV-15.14: rearrange the actual shortcut inequality, without discarding its
core coefficient.  The geometric input is exactly the displayed shortcut. -/
theorem affine_of_shortcut {ε Tinner Touter H : ℝ} (hε : 0 ≤ ε)
    (hshortcut : Tinner ≤ ε * (Touter - Tinner) + H) :
    Tinner ≤ (ε / (1 + ε)) * Touter + (1 - ε / (1 + ε)) * H := by
  have hden : 0 < 1 + ε := by linarith
  have h := (le_div_iff₀ hden).mpr
    (show Tinner * (1 + ε) ≤ ε * Touter + H by nlinarith)
  calc
    Tinner ≤ (ε * Touter + H) / (1 + ε) := h
    _ = _ := by field_simp; ring

/-- SV-15.14: exact finite outward iteration, with the actual outer value. -/
theorem affine_iterate {T H : ℤ → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (hrec : ∀ k : ℤ, T k ≤ q * T (k - 1) + (1 - q) * H k)
    (k : ℤ) (m : ℕ) :
    T k ≤ q ^ m * T (k - (m : ℤ)) +
      (1 - q) * ∑ j ∈ Finset.range m, q ^ j * H (k - (j : ℤ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hstep := mul_le_mul_of_nonneg_left (hrec (k - (m : ℤ)))
        (pow_nonneg hq m)
      calc
        T k ≤ q ^ m * T (k - (m : ℤ)) +
            (1 - q) * ∑ j ∈ Finset.range m, q ^ j * H (k - (j : ℤ)) := ih
        _ ≤ q ^ m * (q * T (k - (m : ℤ) - 1) + (1 - q) * H (k - (m : ℤ))) +
            (1 - q) * ∑ j ∈ Finset.range m, q ^ j * H (k - (j : ℤ)) := by linarith
        _ = _ := by
          rw [Finset.sum_range_succ, pow_succ, Nat.cast_add, Nat.cast_one]
          have hidx : k - (m : ℤ) - 1 = k - ((m : ℤ) + 1) := by omega
          rw [hidx]
          ring

/-- SV-15.14: replacing the outer span by its length cap preserves the exact
coefficient of the core sum. -/
theorem affine_iterate_of_outer_bound {T H : ℤ → ℝ} {q L : ℝ}
    (hq : 0 ≤ q)
    (hrec : ∀ k : ℤ, T k ≤ q * T (k - 1) + (1 - q) * H k)
    (k : ℤ) (m : ℕ) (houter : T (k - (m : ℤ)) ≤ L) :
    T k ≤ q ^ m * L +
      (1 - q) * ∑ j ∈ Finset.range m, q ^ j * H (k - (j : ℤ)) := by
  exact (affine_iterate hq hrec k m).trans
    (add_le_add (mul_le_mul_of_nonneg_left houter (pow_nonneg hq m)) le_rfl)

/-- SV-15.14: only after exact iteration may the factor `1-q` be dropped. -/
theorem affine_iterate_enlarged {T H : ℤ → ℝ} {q L : ℝ}
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hH : ∀ k, 0 ≤ H k)
    (hrec : ∀ k : ℤ, T k ≤ q * T (k - 1) + (1 - q) * H k)
    (k : ℤ) (m : ℕ) (houter : T (k - (m : ℤ)) ≤ L) :
    T k ≤ q ^ m * L + ∑ j ∈ Finset.range m, q ^ j * H (k - (j : ℤ)) := by
  apply (affine_iterate_of_outer_bound hq hrec k m houter).trans
  apply add_le_add le_rfl
  have hsum : 0 ≤ ∑ j ∈ Finset.range m, q ^ j * H (k - (j : ℤ)) :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (pow_nonneg hq j) (hH _))
  nlinarith

/-- The finite core envelope in SV-15.14.  It starts with zero at the stated
outer index; any nonzero initial value remains a separate terminal term. -/
def finiteCoreEnvelope (q : ℝ) (s Y : ℤ → ℝ) (k : ℤ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, q ^ j * (s (k - (j : ℤ)) / s k) * Y (k - (j : ℤ))

@[simp] theorem finiteCoreEnvelope_zero (q : ℝ) (s Y : ℤ → ℝ) (k : ℤ) :
    finiteCoreEnvelope q s Y k 0 = 0 := by simp [finiteCoreEnvelope]

theorem finiteCoreEnvelope_nonneg {q : ℝ} (hq : 0 ≤ q)
    {s Y : ℤ → ℝ} (hs : ∀ k, 0 < s k) (hY : ∀ k, 0 ≤ Y k) (k : ℤ) (m : ℕ) :
    0 ≤ finiteCoreEnvelope q s Y k m := by
  exact Finset.sum_nonneg (fun j _ => mul_nonneg
    (mul_nonneg (pow_nonneg hq j) (div_nonneg (hs _).le (hs _).le)) (hY _))

/-- SV-15.14: finite normalized envelopes obey the stated recurrence, with
the finite depth explicitly decremented. -/
theorem finiteCoreEnvelope_succ (q : ℝ) {s : ℤ → ℝ}
    (hs : ∀ k, s k ≠ 0) (Y : ℤ → ℝ) (k : ℤ) (m : ℕ) :
    finiteCoreEnvelope q s Y k (m + 1) =
      Y k + q * (s (k - 1) / s k) * finiteCoreEnvelope q s Y (k - 1) m := by
  unfold finiteCoreEnvelope
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Int.cast_ofNat_Int, sub_zero, one_mul,
    div_self (hs k)]
  rw [Finset.mul_sum]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.cast_add, Nat.cast_one, pow_succ]
  have hidx : k - ((j : ℤ) + 1) = k - 1 - (j : ℤ) := by omega
  rw [hidx]
  field_simp [hs k, hs (k - 1)]

/-- SV-15.14/SV-15.16: the real span is bounded by a normalized finite core
envelope and its explicit terminal value. -/
theorem span_le_finiteCoreEnvelope {T s Y : ℤ → ℝ} {q L : ℝ}
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hs : ∀ k, 0 < s k) (hY : ∀ k, 0 ≤ Y k)
    (hrec : ∀ k : ℤ, T k ≤ q * T (k - 1) + (1 - q) * (s k * Y k))
    (k : ℤ) (m : ℕ) (houter : T (k - (m : ℤ)) ≤ L) :
    T k ≤ q ^ m * L + s k * finiteCoreEnvelope q s Y k m := by
  have h := affine_iterate_enlarged hq hq1
    (fun k => mul_nonneg (hs k).le (hY k)) hrec k m houter
  convert h using 1
  unfold finiteCoreEnvelope
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  field_simp [(hs k).ne']

/-- SV-15.13: finite variation-of-constants formula for endpoint prefixes.
Taking `a k = q` on good scales and `a k = 1` on bad scales retains each
actual contraction factor, before any good-scale density estimate. -/
theorem variable_affine_iterate {T a H : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hstep : ∀ k, T (k + 1) ≤ a k * T k + H k) (n : ℕ) :
    T n ≤ (∏ i ∈ Finset.range n, a i) * T 0 +
      ∑ j ∈ Finset.range n, (∏ i ∈ Finset.Ico (j + 1) n, a i) * H j := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        T (n + 1) ≤ a n * T n + H n := hstep n
        _ ≤ a n * ((∏ i ∈ Finset.range n, a i) * T 0 +
            ∑ j ∈ Finset.range n, (∏ i ∈ Finset.Ico (j + 1) n, a i) * H j) + H n :=
          add_le_add (mul_le_mul_of_nonneg_left ih (ha n)) le_rfl
        _ = _ := by
          rw [Finset.prod_range_succ, Finset.sum_range_succ, Finset.Ico_self,
            Finset.prod_empty, one_mul, mul_add, Finset.mul_sum]
          have hsum : (∑ j ∈ Finset.range n,
              a n * ((∏ i ∈ Finset.Ico (j + 1) n, a i) * H j)) =
              ∑ j ∈ Finset.range n, (∏ i ∈ Finset.Ico (j + 1) (n + 1), a i) * H j := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [Finset.prod_Ico_succ_top (by simp only [Finset.mem_range] at hj; omega)]
            ring
          rw [hsum]
          ring

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.affine_of_shortcut
#print axioms PositiveQMetric.S15.affine_iterate
#print axioms PositiveQMetric.S15.finiteCoreEnvelope_succ
#print axioms PositiveQMetric.S15.span_le_finiteCoreEnvelope
#print axioms PositiveQMetric.S15.variable_affine_iterate
