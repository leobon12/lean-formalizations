import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-!
# Logarithmic splitting depth in the inverse tail

SV-05.5, equation (5.5), paper text lines 1236–1250 (PDF p. 23).
The same split covers both `ell ≤ n` and the terminal case `n < ell`.
No sign assumption on the annular exponent enters these numerical estimates.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace PositiveQMetric

/-- The split depth is logarithmic, while its spatial reciprocal scale is
at least quadratic in the tail parameter. Constants precede the cutoff. -/
theorem logarithmic_split_bounds (ellA : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∃ t₀ : ℝ, 2 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
      let ell := ⌈2 * (Real.log (t + 2) / Real.log 2)⌉₊ + ellA
      (ell : ℝ) + 1 ≤ K * Real.log (t + 2) ∧
        (t + 2) ^ 2 ≤ (2 : ℝ) ^ ell := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  let K : ℝ := 2 / Real.log 2 + ellA + 2
  refine ⟨K, by dsimp [K]; positivity, max 2 (Real.exp 1), le_max_left _ _, ?_⟩
  intro t ht ell
  have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
  have htexp : Real.exp 1 ≤ t := (le_max_right _ _).trans ht
  have hlog : 1 ≤ Real.log (t + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith : 0 < t + 2)]
    linarith
  have harg : 0 ≤ 2 * (Real.log (t + 2) / Real.log 2) := by positivity
  have hceil := Nat.ceil_lt_add_one harg
  have hceil' := Nat.le_ceil (2 * (Real.log (t + 2) / Real.log 2))
  have hdiv : 2 * (Real.log (t + 2) / Real.log 2) = (2 / Real.log 2) * Real.log (t + 2) := by
    ring
  have hpos2 : 0 ≤ 2 / Real.log 2 := by positivity
  constructor
  · dsimp [ell, K]
    push_cast
    have hnat : 0 ≤ (ellA : ℝ) := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (ellA : ℝ) + 2 by positivity)
    have hc : (⌈2 * (Real.log (t + 2) / Real.log 2)⌉₊ : ℝ) <
        (2 / Real.log 2) * Real.log (t + 2) + 1 := by rw [← hdiv]; exact hceil
    nlinarith
  · have he : 2 * Real.log (t + 2) ≤ (ell : ℝ) * Real.log 2 := by
      have hc2 : 2 * Real.log (t + 2) ≤
          (⌈2 * (Real.log (t + 2) / Real.log 2)⌉₊ : ℝ) * Real.log 2 := by
        have := mul_le_mul_of_nonneg_right hceil' hlog2.le
        have he2 : 2 * (Real.log (t + 2) / Real.log 2) * Real.log 2 =
            2 * Real.log (t + 2) := by field_simp
        linarith
      have hA : (0 : ℝ) ≤ (ellA : ℝ) * Real.log 2 :=
        mul_nonneg (Nat.cast_nonneg ellA) hlog2.le
      dsimp [ell]
      push_cast
      nlinarith
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith

/-- Every deterministic loss linear in the logarithmic split is negligible
compared with the tail parameter. -/
theorem logarithmic_split_loss_small (ellA : ℕ) (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ : ℝ, 2 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
      let ell := ⌈2 * (Real.log (t + 2) / Real.log 2)⌉₊ + ellA
      |A| * ((ell : ℝ) + 1) ≤ ε * t := by
  obtain ⟨K, hK, T, hT, hbound⟩ := logarithmic_split_bounds ellA
  have ht : Tendsto (fun t : ℝ => Real.log (t + 2) / t) atTop (𝓝 0) := by
    have hh := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right atTop 2 tendsto_id)
    simpa only [Function.comp_def, pow_one, one_mul, add_neg_cancel_right, id_eq] using hh
  have hlim := ht.const_mul (|A| * K)
  simp only [mul_zero] at hlim
  obtain ⟨S, hS⟩ := eventually_atTop.mp (hlim.eventually_lt_const hε)
  refine ⟨max T S, hT.trans (le_max_left _ _), fun t ht => ?_⟩
  intro ell
  have htl : T ≤ t := (le_max_left _ _).trans ht
  have hts : S ≤ t := (le_max_right _ _).trans ht
  have htpos : 0 < t := lt_of_lt_of_le (by linarith : (0 : ℝ) < T) htl
  have hh := (div_lt_iff₀ htpos).mp
    (show |A| * K * Real.log (t + 2) / t < ε by
      simpa only [mul_div_assoc, mul_assoc] using hS t hts)
  have hbound' := mul_le_mul_of_nonneg_left (hbound t htl).1 (abs_nonneg A)
  exact hbound'.trans (by nlinarith)

end PositiveQMetric

#print axioms PositiveQMetric.logarithmic_split_bounds
#print axioms PositiveQMetric.logarithmic_split_loss_small
