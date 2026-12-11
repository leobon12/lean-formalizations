import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.Monotone.Defs

/-!
# The parameter convention `Q = d/γ + γ/2` (blueprint D, Lemma 0.1)

For real `d > 0` the map `γ ↦ d/γ + γ/2` is a strictly decreasing bijection `(0, √(2d)) → (√(2d), ∞)`, with inverse
`gammaOfQ d Q = Q − √(Q² − 2d)`, and `γ Q = d + γ²/2` ([CD] (1.2), l. 58–70).

Proof (blueprint D §0). `d/γ + γ/2 − √(2d) = (√(2d) − γ)²/(2γ)`; for `0 < γ₁ < γ₂ < √(2d)` the difference
`f γ₁ − f γ₂ = (γ₂ − γ₁)(d/(γ₁γ₂) − 1/2)` is positive; `Q = d/γ + γ/2` gives `Q² − 2d = (d/γ − γ/2)²` with
`d/γ − γ/2 > 0`, so `Q − √(Q² − 2d) = γ`; conversely `γ := Q − √(Q² − 2d)` solves `γ² − 2Qγ + 2d = 0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set

namespace ConformalDimension

/-- The inverse of the parameter map `γ ↦ d/γ + γ/2` on `(√(2d), ∞)` (blueprint D, Lemma 0.1):
`γ(Q) = Q − √(Q² − 2d)`. -/
def gammaOfQ (d Q : ℝ) : ℝ := Q - Real.sqrt (Q ^ 2 - 2 * d)

theorem gammaOfQ_def (d Q : ℝ) : gammaOfQ d Q = Q - Real.sqrt (Q ^ 2 - 2 * d) := rfl

variable {d γ Q : ℝ}

/-- `γ (d/γ + γ/2) = d + γ²/2` (blueprint D, Lemma 0.1, last identity). -/
theorem mul_div_add_half (d : ℝ) (hγ : γ ≠ 0) : γ * (d / γ + γ / 2) = d + γ ^ 2 / 2 := by
  field_simp

/-- `d/γ + γ/2 − √(2d) = (√(2d) − γ)²/(2γ)`. -/
theorem div_add_half_sub_sqrt (hd : 0 ≤ d) (hγ : γ ≠ 0) :
    d / γ + γ / 2 - Real.sqrt (2 * d) = (Real.sqrt (2 * d) - γ) ^ 2 / (2 * γ) := by
  have hs : Real.sqrt (2 * d) ^ 2 = 2 * d := Real.sq_sqrt (by positivity)
  generalize Real.sqrt (2 * d) = s at hs ⊢
  field_simp
  linear_combination (-1 : ℝ) * hs

/-- AM–GM: `√(2d) ≤ d/γ + γ/2` for `γ > 0`. -/
theorem sqrt_le_div_add_half (hd : 0 ≤ d) (hγ : 0 < γ) : Real.sqrt (2 * d) ≤ d / γ + γ / 2 := by
  have h := div_add_half_sub_sqrt hd hγ.ne'
  have : 0 ≤ (Real.sqrt (2 * d) - γ) ^ 2 / (2 * γ) := by positivity
  linarith

/-- The parameter map takes `(0, √(2d))` into `(√(2d), ∞)`. -/
theorem sqrt_lt_div_add_half (hd : 0 ≤ d) (hγ : 0 < γ) (hγc : γ < Real.sqrt (2 * d)) :
    Real.sqrt (2 * d) < d / γ + γ / 2 := by
  have h := div_add_half_sub_sqrt hd hγ.ne'
  have h1 : 0 < (Real.sqrt (2 * d) - γ) ^ 2 := pow_pos (sub_pos.mpr hγc) 2
  have : 0 < (Real.sqrt (2 * d) - γ) ^ 2 / (2 * γ) := div_pos h1 (by positivity)
  linarith

/-- The parameter map is strictly decreasing on `(0, √(2d))`. -/
theorem strictAntiOn_div_add_half (hd : 0 ≤ d) :
    StrictAntiOn (fun γ : ℝ => d / γ + γ / 2) (Ioo 0 (Real.sqrt (2 * d))) := by
  intro a ha b hb hab
  have ha0 : 0 < a := ha.1
  have hb0 : 0 < b := hb.1
  have hs : Real.sqrt (2 * d) ^ 2 = 2 * d := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ Real.sqrt (2 * d) := Real.sqrt_nonneg _
  -- `a b < 2d`
  have hab2 : a * b < 2 * d := by
    have h1 : a * b < Real.sqrt (2 * d) * Real.sqrt (2 * d) :=
      mul_lt_mul'' ha.2 hb.2 ha0.le hb0.le
    nlinarith
  have key : (d / b + b / 2) < d / a + a / 2 := by
    have h : d / a + a / 2 - (d / b + b / 2) = (b - a) * (2 * d - a * b) / (2 * (a * b)) := by
      field_simp
      ring
    have : 0 < (b - a) * (2 * d - a * b) / (2 * (a * b)) :=
      div_pos (mul_pos (sub_pos.mpr hab) (sub_pos.mpr hab2)) (by positivity)
    linarith
  exact key

/-- For `√(2d) < Q`, `0 < Q² − 2d`. -/
theorem sq_sub_pos_of_sqrt_lt (hd : 0 ≤ d) (hQ : Real.sqrt (2 * d) < Q) : 0 < Q ^ 2 - 2 * d := by
  have hs : Real.sqrt (2 * d) ^ 2 = 2 * d := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ Real.sqrt (2 * d) := Real.sqrt_nonneg _
  nlinarith

/-- `γ(Q) > 0` for `√(2d) < Q`, `d > 0`. -/
theorem gammaOfQ_pos (hd : 0 < d) (hQ : Real.sqrt (2 * d) < Q) : 0 < gammaOfQ d Q := by
  have hQ0 : 0 < Q := lt_of_le_of_lt (Real.sqrt_nonneg _) hQ
  have h1 : Real.sqrt (Q ^ 2 - 2 * d) < Q := by
    rw [Real.sqrt_lt' hQ0]
    linarith
  rw [gammaOfQ]
  linarith

/-- `γ(Q) < √(2d)` for `√(2d) < Q`, `d > 0`. -/
theorem gammaOfQ_lt_sqrt (hd : 0 < d) (hQ : Real.sqrt (2 * d) < Q) :
    gammaOfQ d Q < Real.sqrt (2 * d) := by
  have hs : Real.sqrt (2 * d) ^ 2 = 2 * d := Real.sq_sqrt (by positivity)
  have hspos : 0 < Real.sqrt (2 * d) := Real.sqrt_pos.mpr (by positivity)
  have hpos := sq_sub_pos_of_sqrt_lt hd.le hQ
  -- `Q − √(2d) < √(Q² − 2d)`: compare squares
  have h1 : Q - Real.sqrt (2 * d) < Real.sqrt (Q ^ 2 - 2 * d) := by
    rw [Real.lt_sqrt (by linarith)]
    nlinarith
  rw [gammaOfQ]
  linarith

/-- `d/γ(Q) + γ(Q)/2 = Q` for `√(2d) < Q`, `d > 0`. -/
theorem div_add_half_gammaOfQ (hd : 0 < d) (hQ : Real.sqrt (2 * d) < Q) :
    d / gammaOfQ d Q + gammaOfQ d Q / 2 = Q := by
  have hγ := gammaOfQ_pos hd hQ
  have hpos := sq_sub_pos_of_sqrt_lt hd.le hQ
  have hr : Real.sqrt (Q ^ 2 - 2 * d) ^ 2 = Q ^ 2 - 2 * d := Real.sq_sqrt hpos.le
  -- `γ² − 2Qγ + 2d = 0`
  have hquad : gammaOfQ d Q ^ 2 - 2 * Q * gammaOfQ d Q + 2 * d = 0 := by
    rw [gammaOfQ]
    linear_combination hr
  field_simp
  linear_combination hquad

/-- `γ(d/γ + γ/2) = γ` for `0 < γ < √(2d)`. -/
theorem gammaOfQ_div_add_half (hd : 0 ≤ d) (hγ : 0 < γ) (hγc : γ < Real.sqrt (2 * d)) :
    gammaOfQ d (d / γ + γ / 2) = γ := by
  have hs : Real.sqrt (2 * d) ^ 2 = 2 * d := Real.sq_sqrt (by positivity)
  have hγ2 : γ ^ 2 < 2 * d := by
    have h0 : 0 ≤ γ := hγ.le
    nlinarith
  have hpos : 0 < d / γ - γ / 2 := by
    have h : d / γ - γ / 2 = (2 * d - γ ^ 2) / (2 * γ) := by
      field_simp
    rw [h]
    exact div_pos (by linarith) (by positivity)
  have hsq : (d / γ + γ / 2) ^ 2 - 2 * d = (d / γ - γ / 2) ^ 2 := by
    field_simp
    ring
  rw [gammaOfQ, hsq, Real.sqrt_sq hpos.le]
  ring

/-- `γ(Q) · Q = d + γ(Q)²/2`. -/
theorem gammaOfQ_mul (hd : 0 < d) (hQ : Real.sqrt (2 * d) < Q) :
    gammaOfQ d Q * Q = d + gammaOfQ d Q ^ 2 / 2 := by
  have h := mul_div_add_half d (gammaOfQ_pos hd hQ).ne'
  rwa [div_add_half_gammaOfQ hd hQ] at h

/-- **Lemma 0.1 (bijection).** For `d > 0`, `γ ↦ d/γ + γ/2` maps `(0, √(2d))` bijectively onto `(√(2d), ∞)`. -/
theorem bijOn_div_add_half (hd : 0 < d) :
    BijOn (fun γ : ℝ => d / γ + γ / 2) (Ioo 0 (Real.sqrt (2 * d))) (Ioi (Real.sqrt (2 * d))) := by
  refine ⟨fun _ hγ => sqrt_lt_div_add_half hd.le hγ.1 hγ.2, (strictAntiOn_div_add_half hd.le).injOn, ?_⟩
  intro Q hQ
  exact ⟨gammaOfQ d Q, ⟨gammaOfQ_pos hd hQ, gammaOfQ_lt_sqrt hd hQ⟩, div_add_half_gammaOfQ hd hQ⟩

/-- **Lemma 0.1 (inverse).** `gammaOfQ d` inverts `γ ↦ d/γ + γ/2` between `(0, √(2d))` and `(√(2d), ∞)`. -/
theorem invOn_gammaOfQ (hd : 0 < d) :
    InvOn (gammaOfQ d) (fun γ : ℝ => d / γ + γ / 2) (Ioo 0 (Real.sqrt (2 * d))) (Ioi (Real.sqrt (2 * d))) :=
  ⟨fun _ hγ => gammaOfQ_div_add_half hd.le hγ.1 hγ.2, fun _ hQ => div_add_half_gammaOfQ hd hQ⟩

/-- **Lemma 0.1 (existence form).** Every `Q > √(2d)` is `d/γ + γ/2` for some (namely `γ = gammaOfQ d Q`)
`γ ∈ (0, √(2d))`. -/
theorem exists_gamma_of_sqrt_lt (hd : 0 < d) (hQ : Real.sqrt (2 * d) < Q) :
    ∃ γ : ℝ, 0 < γ ∧ γ < Real.sqrt (2 * d) ∧ Q = d / γ + γ / 2 :=
  ⟨gammaOfQ d Q, gammaOfQ_pos hd hQ, gammaOfQ_lt_sqrt hd hQ, (div_add_half_gammaOfQ hd hQ).symm⟩

end ConformalDimension
