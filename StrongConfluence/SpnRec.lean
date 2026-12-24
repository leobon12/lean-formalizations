import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# The visit spans, part 1: the recursion of the visit spans (numbers only)

Clause (a) of the visit spans, the geometric series of the span bound, and the form with an additive excess.
In the application `T j` is the span of the `j`-th set, `κ = C κ₀ A` the coefficient of the shell
step, `θ = κ / (1 + κ)`, so `1 / (1 + κ) = 1 - θ`.
-/

set_option autoImplicit false
open Finset
open scoped ENNReal

namespace StrongConfluence.Spn

/-- **The visit spans, part (a).** `T_j ≤ θ T_{j+1} + c_j` for `j < n` gives `T_0 ≤ θ^n T_n + Σ_{j<n} θ^j c_j`. -/
theorem recursion {T c : ℕ → ℝ} {θ : ℝ} (hθ : 0 ≤ θ) (n : ℕ)
    (h : ∀ j < n, T j ≤ θ * T (j + 1) + c j) :
    T 0 ≤ θ ^ n * T n + ∑ j ∈ range n, θ ^ j * c j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih fun j hj => h j (by omega)
    have h2 := mul_le_mul_of_nonneg_left (h n (by omega)) (pow_nonneg hθ n)
    rw [sum_range_succ, pow_succ]
    linarith

/-- The contraction factor `θ = κ / (1 + κ)` of a shell step with coefficient `κ`. -/
noncomputable def factor (κ : ℝ) : ℝ := κ / (1 + κ)

lemma factor_nonneg {κ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ factor κ := div_nonneg hκ (by linarith)

lemma factor_lt_one {κ : ℝ} (hκ : 0 ≤ κ) : factor κ < 1 :=
  (div_lt_one (by linarith)).2 (by linarith)

lemma one_sub_factor {κ : ℝ} (hκ : 0 ≤ κ) : 1 - factor κ = 1 / (1 + κ) := by
  have : 1 + κ ≠ 0 := by linarith
  rw [factor]; field_simp; ring

/-- `T ≤ κ (T' - T) + c` solved for `T`. -/
lemma le_factor_mul {T T' κ c : ℝ} (hκ : 0 ≤ κ) (h : T ≤ κ * (T' - T) + c) :
    T ≤ factor κ * T' + (1 - factor κ) * c := by
  have h1 : (0 : ℝ) < 1 + κ := by linarith
  rw [one_sub_factor hκ, factor, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
    le_div_iff₀ h1]
  linarith

/-- The same with an additive excess: `T - e` contracts (used for minimizers up to an additive error). -/
lemma sub_le_factor_mul {T T' κ e : ℝ} (hκ : 0 ≤ κ) (h : T ≤ κ * (T' - T) + e) :
    T - e ≤ factor κ * (T' - e) := by
  have := le_factor_mul hκ h
  linarith

/-- Finite form of the span bound. -/
theorem span_recursion {T c : ℕ → ℝ} {κ : ℝ} (hκ : 0 ≤ κ) (n : ℕ)
    (h : ∀ j < n, T j ≤ κ * (T (j + 1) - T j) + c j) :
    T 0 ≤ factor κ ^ n * T n + (1 - factor κ) * ∑ j ∈ range n, factor κ ^ j * c j := by
  have := recursion (c := fun j => (1 - factor κ) * c j) (factor_nonneg hκ) n
    fun j hj => le_factor_mul hκ (h j hj)
  rw [mul_sum]
  refine this.trans (le_of_eq ?_)
  congr 1
  exact sum_congr rfl fun j _ => by ring

/-- **The span bound, infinite form.** If the `T j` have a common bound (the length of the curve), the
terminal term vanishes.  A constant excess `e` contributes exactly `e`. -/
theorem span_series {T c : ℕ → ℝ} {κ B e : ℝ} (hκ : 0 ≤ κ) (hB : ∀ j, T j ≤ B)
    (hc : ∀ j, 0 ≤ c j) (hsum : Summable fun j => factor κ ^ j * c j)
    (h : ∀ j, T j ≤ κ * (T (j + 1) - T j) + (c j + e)) :
    T 0 ≤ (1 - factor κ) * ∑' j, factor κ ^ j * c j + e := by
  have h0 := factor_nonneg hκ
  have h1 := factor_lt_one hκ
  have hn : ∀ n, T 0 - e ≤ factor κ ^ n * (B - e) +
      (1 - factor κ) * ∑' j, factor κ ^ j * c j := by
    intro n
    have := span_recursion (T := fun j => T j - e) hκ n fun j _ => by
      have := h j
      change T j - e ≤ κ * (T (j + 1) - e - (T j - e)) + c j
      linarith
    refine this.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (by linarith [hB n]) (pow_nonneg h0 n)
    · exact mul_le_mul_of_nonneg_left
        (hsum.sum_le_tsum _ fun j _ => mul_nonneg (pow_nonneg h0 j) (hc j)) (by linarith)
  have hlim : Filter.Tendsto (fun n : ℕ => factor κ ^ n * (B - e) +
      (1 - factor κ) * ∑' j, factor κ ^ j * c j) Filter.atTop
      (nhds (0 * (B - e) + (1 - factor κ) * ∑' j, factor κ ^ j * c j)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const _).add_const _
  have := ge_of_tendsto' hlim hn
  linarith

/-- The span bound in `[0, ∞]`: no summability is needed, and the right side is a measurable function of the
`c j`. -/
theorem span_series_ennreal {T c : ℕ → ℝ} {κ B e : ℝ} (hκ : 0 ≤ κ) (hB : ∀ j, T j ≤ B)
    (hc : ∀ j, 0 ≤ c j) (h : ∀ j, T j ≤ κ * (T (j + 1) - T j) + (c j + e)) :
    ENNReal.ofReal (T 0) ≤ ENNReal.ofReal (1 - factor κ) *
      ∑' j, ENNReal.ofReal (factor κ) ^ j * ENNReal.ofReal (c j) + ENNReal.ofReal e := by
  have h0 := factor_nonneg hκ
  have h1 := factor_lt_one hκ
  have hterm : ∀ j, ENNReal.ofReal (factor κ) ^ j * ENNReal.ofReal (c j) =
      ENNReal.ofReal (factor κ ^ j * c j) := fun j => by
    rw [ENNReal.ofReal_mul (pow_nonneg h0 j), ENNReal.ofReal_pow h0]
  have hnn : ∀ j, 0 ≤ factor κ ^ j * c j := fun j => mul_nonneg (pow_nonneg h0 j) (hc j)
  simp_rw [hterm]
  by_cases hsum : Summable fun j => factor κ ^ j * c j
  · rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum, ← ENNReal.ofReal_mul (by linarith)]
    exact (ENNReal.ofReal_le_ofReal (span_series hκ hB hc hsum h)).trans ENNReal.ofReal_add_le
  · have htop : ∑' j, ENNReal.ofReal (factor κ ^ j * c j) = ⊤ := by
      by_contra hne
      refine hsum ((ENNReal.summable_toReal hne).congr fun j => ?_)
      exact ENNReal.toReal_ofReal (hnn j)
    rw [htop, ENNReal.mul_top (by simpa using h1), top_add]
    exact le_top

end StrongConfluence.Spn
