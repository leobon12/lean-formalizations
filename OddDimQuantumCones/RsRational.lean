import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Proposition 7.2 (i): the spectrum is not rational

`ξ coth(πξ/2) - |ξ|` decays exponentially, so a polynomial identity `|Q|² q = p` makes two polynomials vanish.
This replaces the meromorphic continuation and the count of poles in the paper.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Topology Polynomial

namespace OddDimQuantumCones.Rs

/-- A polynomial which is `O(poly · e^{-x})` at `+∞` is zero. -/
lemma eq_zero_of_abs_le_div_exp (A R : ℝ[X]) (h : ∀ᶠ x : ℝ in atTop, |A.eval x| ≤ |R.eval x / Real.exp x|) :
    A = 0 := by
  have h0 : Tendsto (fun x : ℝ => A.eval x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x => |R.eval x / Real.exp x|) (by simpa [Real.norm_eq_abs] using h) ?_
    simpa using (Polynomial.tendsto_div_exp_atTop R).abs
  have h1 := (Polynomial.tendsto_nhds_iff A).1 h0
  exact Polynomial.leadingCoeff_eq_zero.1 h1.1

/-- `ξ coth(πξ/2) - ξ` is at most `ξ e^{-ξ}` for `ξ ≥ 1`. -/
lemma abs_coth_sub_le {ξ : ℝ} (hξ : 1 ≤ ξ) :
    |ξ * Real.cosh (Real.pi * ξ / 2) / Real.sinh (Real.pi * ξ / 2) - ξ| ≤ ξ / Real.exp ξ := by
  set x := Real.pi * ξ / 2 with hx
  have hxξ : ξ ≤ x := by rw [hx]; nlinarith [Real.pi_gt_three]
  have hs : 1 ≤ Real.sinh x := (hξ.trans hxξ).trans (Real.self_le_sinh_iff.2 (by linarith))
  have hs0 : 0 < Real.sinh x := by linarith
  have e : ξ * Real.cosh x / Real.sinh x - ξ = ξ * (Real.exp (-x) / Real.sinh x) := by
    rw [← Real.cosh_sub_sinh x]; field_simp
  have h1 : Real.exp (-x) / Real.sinh x ≤ Real.exp (-ξ) :=
    (div_le_self (Real.exp_pos _).le hs).trans (Real.exp_le_exp.2 (by linarith))
  have e2 : ξ / Real.exp ξ = ξ * Real.exp (-ξ) := by rw [Real.exp_neg, div_eq_mul_inv]
  rw [e, abs_of_nonneg (by positivity), e2]
  exact mul_le_mul_of_nonneg_left h1 (by linarith)

/-- A function given by the formula (2.5) off `0` is not a quotient of polynomials. -/
theorem not_rational_of_formula (m : ℕ) {c : ℝ} (hc : 0 < c) (F : ℝ → ℝ)
    (hF : ∀ ξ : ℝ, ξ ≠ 0 → F ξ = c * (ξ * Real.cosh (Real.pi * ξ / 2) / Real.sinh (Real.pi * ξ / 2)) /
      ∏ j ∈ Finset.range m, (ξ ^ 2 + (2 * (j : ℝ) + 1) ^ 2)) :
    ¬ ∃ p q : ℝ[X], q ≠ 0 ∧ ∀ ξ : ℝ, F ξ * q.eval ξ = p.eval ξ := by
  rintro ⟨p, q, hq, hpq⟩
  let g : ℝ → ℝ := fun ξ => ξ * Real.cosh (Real.pi * ξ / 2) / Real.sinh (Real.pi * ξ / 2)
  let R : ℝ[X] := ∏ j ∈ Finset.range m, (X ^ 2 + C ((2 * (j : ℝ) + 1) ^ 2))
  have hR : ∀ ξ : ℝ, R.eval ξ = ∏ j ∈ Finset.range m, (ξ ^ 2 + (2 * (j : ℝ) + 1) ^ 2) := fun ξ => by
    simp [R, eval_prod]
  have hR0 : ∀ ξ : ℝ, 0 < R.eval ξ := fun ξ => by
    rw [hR]; exact Finset.prod_pos fun j _ => by positivity
  have key : ∀ ξ : ℝ, ξ ≠ 0 → c * g ξ * q.eval ξ = p.eval ξ * R.eval ξ := fun ξ hξ => by
    have h2 : F ξ = c * g ξ / R.eval ξ := by rw [hF ξ hξ, hR]
    rw [← hpq ξ, h2]
    have := (hR0 ξ).ne'
    field_simp
  have hgneg : ∀ ξ : ℝ, g (-ξ) = g ξ := fun ξ => by
    have e : Real.pi * -ξ / 2 = -(Real.pi * ξ / 2) := by ring
    simp only [g, e, Real.cosh_neg, Real.sinh_neg]
    rw [neg_mul, neg_div_neg_eq]
  have hA : C c * X * q - p * R = 0 := by
    refine eq_zero_of_abs_le_div_exp _ (C c * X * q) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with ξ hξ
    have e : (C c * X * q - p * R).eval ξ = -(c * q.eval ξ) * (g ξ - ξ) := by
      simp only [eval_sub, eval_mul, eval_C, eval_X]
      rw [← key ξ (by positivity)]; ring
    rw [e, abs_mul, abs_neg]
    have h : |c * q.eval ξ| * |g ξ - ξ| ≤ |(C c * X * q).eval ξ / Real.exp ξ| := calc
      |c * q.eval ξ| * |g ξ - ξ| ≤ |c * q.eval ξ| * (ξ / Real.exp ξ) :=
          mul_le_mul_of_nonneg_left (abs_coth_sub_le hξ) (abs_nonneg _)
      _ = |(C c * X * q).eval ξ / Real.exp ξ| := by
          have e2 : (C c * X * q).eval ξ / Real.exp ξ = (c * q.eval ξ) * (ξ / Real.exp ξ) := by
            simp only [eval_mul, eval_C, eval_X]; ring
          have e3 : 0 ≤ ξ / Real.exp ξ := by positivity
          rw [e2, abs_mul (c * _) (ξ / Real.exp ξ), abs_of_nonneg e3]
    exact h
  have hB : (C c * X * q + p * R).comp (-X) = 0 := by
    refine eq_zero_of_abs_le_div_exp _ (C c * X * q.comp (-X)) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with ξ hξ
    have e : ((C c * X * q + p * R).comp (-X)).eval ξ = (c * q.eval (-ξ)) * (g ξ - ξ) := by
      simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_neg]
      rw [← key (-ξ) (by linarith : -ξ < 0).ne, hgneg]; ring
    rw [e, abs_mul]
    have h : |c * q.eval (-ξ)| * |g ξ - ξ| ≤ |(C c * X * q.comp (-X)).eval ξ / Real.exp ξ| := calc
      |c * q.eval (-ξ)| * |g ξ - ξ| ≤ |c * q.eval (-ξ)| * (ξ / Real.exp ξ) :=
          mul_le_mul_of_nonneg_left (abs_coth_sub_le hξ) (abs_nonneg _)
      _ = |(C c * X * q.comp (-X)).eval ξ / Real.exp ξ| := by
          have e2 : (C c * X * q.comp (-X)).eval ξ / Real.exp ξ = (c * q.eval (-ξ)) * (ξ / Real.exp ξ) := by
            simp only [eval_mul, eval_C, eval_X, eval_comp, eval_neg]; ring
          have e3 : 0 ≤ ξ / Real.exp ξ := by positivity
          rw [e2, abs_mul (c * _) (ξ / Real.exp ξ), abs_of_nonneg e3]
    exact h
  have hB' : C c * X * q + p * R = 0 := by
    have := congrArg (fun P : ℝ[X] => P.comp (-X)) hB
    simpa only [comp_assoc, neg_comp, X_comp, neg_neg, comp_X, zero_comp] using this
  have h2 : C (2 * c) * X * q = 0 := by
    have : C (2 * c) * X * q = (C c * X * q - p * R) + (C c * X * q + p * R) := by
      rw [C_mul]; simp only [map_ofNat]; ring
    rw [this, hA, hB', add_zero]
  rcases mul_eq_zero.1 h2 with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact (by positivity : (2 * c) ≠ 0) (C_eq_zero.1 h)
    · exact X_ne_zero h
  · exact hq h

end OddDimQuantumCones.Rs
