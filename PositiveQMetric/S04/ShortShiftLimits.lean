import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Numerical short-shift consequences (SV-04.4 and SV-04.8)

Paper Lemma 4.2, (4.5)–(4.7), source text lines 950–1002, and the
almost-superadditive estimate (4.9), lines 1044–1081 (PDF pp. 18–20).
These numerical helpers consume precisely the preceding numerical estimates;
they do not claim to prove their field/quantile predecessors.
-/

set_option autoImplicit false

open Filter Topology

namespace PositiveQMetric

/-- SV-04.4: a change by a sublinear number of cutoff levels has sublinear
effect, from the square-root band-shift estimate. -/
theorem short_shift_div_tendsto_zero
    (f : ℕ → ℝ) (C : ℝ)
    (hshift : ∀ j n : ℕ, j < n →
      |f n - f j| ≤ C * Real.sqrt (((n - j : ℕ) : ℝ) * ((n : ℝ) + 1)))
    (j : ℕ → ℕ) (hj : ∀ n, j n ≤ n)
    (hgap : Tendsto (fun n : ℕ => ((n - j n : ℕ) : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (f n - f (j n)) / n) atTop (𝓝 0) := by
  have hC : 0 ≤ C := by
    have h := hshift 0 1 (by omega)
    norm_num at h
    have := Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)
    nlinarith [abs_nonneg (f 1 - f 0)]
  have hfactor : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    convert tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)) using 1
    norm_num
  have hz : Tendsto (fun n : ℕ => C * Real.sqrt
      ((((n - j n : ℕ) : ℝ) / n) * (1 + 1 / (n : ℝ)))) atTop (𝓝 0) := by
    simpa using (hgap.mul hfactor).sqrt.const_mul C
  apply squeeze_zero_norm' (a := fun n : ℕ =>
    C * Real.sqrt (((n - j n : ℕ) : ℝ) / n * (1 + 1 / (n : ℝ))))
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hdiff : |f n - f (j n)| ≤
        C * Real.sqrt (((n - j n : ℕ) : ℝ) * ((n : ℝ) + 1)) := by
      rcases eq_or_lt_of_le (hj n) with heq | hlt
      · rw [heq, sub_self, abs_zero]
        positivity
      · exact hshift (j n) n hlt
    have he : (((n - j n : ℕ) : ℝ) / n) * (1 + 1 / (n : ℝ)) =
        (((n - j n : ℕ) : ℝ) * ((n : ℝ) + 1)) / (n : ℝ) ^ 2 := by
      field_simp
      <;> ring
    rw [he, Real.sqrt_div (by positivity), Real.sqrt_sq (Nat.cast_nonneg n)]
    simpa only [Real.norm_eq_abs, abs_div, abs_of_pos hn', mul_div_assoc] using
      div_le_div_of_nonneg_right hdiff hn'.le
  · exact hz

/-- SV-04.4: the normalized logarithmic sequences are bounded whenever the
unnormalized sequence has the stated linear growth bound. The zero index is
included with Lean's ordinary real division convention. -/
theorem abs_normalized_le_of_linear_growth (f : ℕ → ℝ) (C : ℝ)
    (hgrowth : ∀ n : ℕ, |f n| ≤ C * ((n : ℝ) + 1)) (n : ℕ) :
    |f n / n| ≤ 2 * C := by
  have hC : 0 ≤ C := (abs_nonneg (f 0)).trans (by simpa using hgrowth 0)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using (show 0 ≤ 2 * C by positivity)
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [abs_div, abs_of_pos hn']
    calc
      |f n| / n ≤ C * ((n : ℝ) + 1) / n :=
        div_le_div_of_nonneg_right (hgrowth n) hn'.le
      _ ≤ 2 * C := (div_le_iff₀ hn').mpr (by
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith)

/-- The two eventual boundedness facts needed to use real limsups in
SV-04.4 and the point-envelope calculation SV-04.16. -/
theorem normalized_boundedUnder_of_linear_growth (f : ℕ → ℝ) (C : ℝ)
    (hgrowth : ∀ n : ℕ, |f n| ≤ C * ((n : ℝ) + 1)) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => f n / n) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => f n / n) := by
  have hb := fun n => abs_le.mp (abs_normalized_le_of_linear_growth f C hgrowth n)
  constructor
  · change ∃ B, ∀ᶠ n : ℕ in atTop, f n / n ≤ B
    exact ⟨2 * C, Eventually.of_forall fun n => (hb n).2⟩
  · change ∃ B, ∀ᶠ n : ℕ in atTop, B ≤ f n / n
    exact ⟨-(2 * C), Eventually.of_forall fun n => (hb n).1⟩

/-- SV-04.8's numerical absorption of the logarithmic error into the exact
`2/3` power used in the subsequent near-superadditive limit argument. -/
theorem sqrt_mul_log_add_two_le_three_mul_rpow {x : ℝ} (hx : 1 ≤ x) :
    Real.sqrt (x * Real.log (x + 2)) ≤ 3 * x ^ (2 / 3 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hlog := Real.log_le_rpow_div (x := x + 2) (ε := (1 / 3 : ℝ))
    (by linarith) (by norm_num)
  have hpow : (x + 2) ^ (1 / 3 : ℝ) ≤ (3 : ℝ) ^ (1 / 3 : ℝ) * x ^ (1 / 3 : ℝ) := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hx0.le]
    exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have hthree : (3 : ℝ) ^ (1 / 3 : ℝ) ≤ 3 := by
    convert Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      (show (1 / 3 : ℝ) ≤ 1 by norm_num) using 1
    simp
  have hlogbound : Real.log (x + 2) ≤ 9 * x ^ (1 / 3 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hthree
      (Real.rpow_nonneg hx0.le (1 / 3 : ℝ))
    norm_num at hlog
    linarith
  have hsq : (x ^ (2 / 3 : ℝ)) ^ 2 = x * x ^ (1 / 3 : ℝ) := by
    rw [pow_two, ← Real.rpow_add hx0,
      show (2 / 3 : ℝ) + 2 / 3 = 1 + 1 / 3 by ring,
      Real.rpow_add hx0, Real.rpow_one]
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · rw [mul_pow, hsq]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left hlogbound hx0.le]

/-- Natural-index form of the error absorption, including depth zero. -/
theorem sqrt_nat_mul_log_add_two_le_three_mul_rpow (n : ℕ) :
    Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) + 2)) ≤
      3 * (n : ℝ) ^ (2 / 3 : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · exact sqrt_mul_log_add_two_le_three_mul_rpow (by exact_mod_cast hn)

#print axioms short_shift_div_tendsto_zero
#print axioms normalized_boundedUnder_of_linear_growth
#print axioms sqrt_nat_mul_log_add_two_le_three_mul_rpow

end PositiveQMetric
