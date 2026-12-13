import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# G: Lemma 7.1 — the elementary Young bounds (7.1)–(7.2) (packet G2-P7a of PLAN-G)

Source: G p. 18, Lemma 7.1, with the notation (4.1) (G p. 9): `L = log(e/ξ)`, `ℓ = |1 − a_ξ|`,
`ω = ξ L² + ℓ log(e/ℓ)` (the `ℓ`-term is `0` at `ℓ = 0`; in Lean `0 * log (e / 0) = 0` automatically),
`δ = ξ^{2/3}`, `S = δ + √ℓ`, `m_p = ‖M‖_p`.

* `young71_general`: for `0 < ξ ≤ 1`, every `u ≥ 0` and `ε > 0`,
  `ξ √(u log(e/u)) ≤ ε u + (1 + 1/(2ε)) ξ² log(e/ξ)`.
* `young71` (**(7.1)**, G's form): `∀ ε > 0, ∃ C_ε, ∀ ξ ∈ (0, 1/2), ∀ u ∈ [0, 1/2]`, the same bound with `C_ε`.
* `young72` (**(7.2)**): `∃ C, ∀ ξ ∈ (0, 1], ∀ ℓ ≥ 0, ∀ m ≥ 0`,
  `ξ √(m + ω) + ℓ + ξ² ≤ C (ξ √m + (ξ^{2/3} + √ℓ)²)` (here `C = 19`).
* `lemma71_young`: the conjunction (7.1) ∧ (7.2).

Proof (simpler than G's case split; flaw note SIMPLER in the report). For `u > 0`,
`log(e/u) = log(e/ξ²) + log(ξ²/u) ≤ 2 log(e/ξ) + ξ²/u − 1`, so `u log(e/u) ≤ 2uL + ξ²` for every `u ≥ 0` (no upper bound
on `u` and no case `u ≤ ξ²`). Hence `ξ √(u log(e/u)) ≤ ξ √(2uL) + ξ²`, and the quadratic Young inequality gives
`ξ √(2uL) ≤ εu + ξ² L/(2ε)`. For (7.2), `√(m + ω) ≤ √m + ξ^{1/2} L + √(ℓ log(e/ℓ))`, (7.1) with `ε = 1` and `u = ℓ`
(valid for every `ℓ ≥ 0`, so G's implicit requirement `ℓ ≤ 1/2` — flaw IMPRECISE in the report — is not needed), and with
`a = ξ^{1/6}`: `a L ≤ 7` (from `log x ≤ 6 x^{1/6}`), so `ξ^{3/2} L = a⁹ L ≤ 7 a⁸ = 7 ξ^{4/3}` and `ξ² L ≤ 7 ξ^{4/3}` hold for
every `ξ ∈ (0, 1]` (not only for small `ξ`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Real Set

namespace SmallParameterAllDim.G

/-- `√(x + y) ≤ √x + √y` for `x ≥ 0` and any real `y` (with `√y = 0` for `y < 0`). -/
theorem sqrt_add_le_of_nonneg {x y : ℝ} (hx : 0 ≤ x) : √(x + y) ≤ √x + √y := by
  rcases le_total y 0 with hy | hy
  · calc √(x + y) ≤ √x := Real.sqrt_le_sqrt (by linarith)
      _ ≤ √x + √y := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  · refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

/-- `log (e / ξ) ≥ 1` for `0 < ξ ≤ 1`. -/
theorem one_le_log_exp_div {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) : 1 ≤ Real.log (Real.exp 1 / ξ) := by
  rw [Real.log_div (Real.exp_pos 1).ne' hξ.ne', Real.log_exp]
  have : Real.log ξ ≤ 0 := Real.log_nonpos hξ.le hξ1
  linarith

/-- The key elementary bound `u log(e/u) ≤ 2 u log(e/ξ) + ξ²`, for every `u ≥ 0` and `ξ > 0`. -/
theorem mul_log_exp_div_le {ξ u : ℝ} (hξ : 0 < ξ) (hu : 0 ≤ u) :
    u * Real.log (Real.exp 1 / u) ≤ 2 * u * Real.log (Real.exp 1 / ξ) + ξ ^ 2 := by
  rcases hu.eq_or_lt with rfl | hu0
  · simp only [div_zero, Real.log_zero, mul_zero, zero_mul, zero_add]
    positivity
  have hsplit : Real.log (Real.exp 1 / u) = Real.log (Real.exp 1 / ξ ^ 2) + Real.log (ξ ^ 2 / u) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have hlog2 : Real.log (Real.exp 1 / ξ ^ 2) ≤ 2 * Real.log (Real.exp 1 / ξ) := by
    rw [Real.log_div (Real.exp_pos 1).ne' (by positivity), Real.log_div (Real.exp_pos 1).ne' hξ.ne',
      Real.log_exp, Real.log_pow]
    push_cast
    linarith
  have hlog3 : Real.log (ξ ^ 2 / u) ≤ ξ ^ 2 / u - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [hsplit, mul_add]
  have e1 : u * Real.log (Real.exp 1 / ξ ^ 2) ≤ u * (2 * Real.log (Real.exp 1 / ξ)) :=
    mul_le_mul_of_nonneg_left hlog2 hu
  have e2 : u * Real.log (ξ ^ 2 / u) ≤ u * (ξ ^ 2 / u - 1) := mul_le_mul_of_nonneg_left hlog3 hu
  have e3 : u * (ξ ^ 2 / u - 1) = ξ ^ 2 - u := by field_simp
  nlinarith

/-- **(7.1), general form.** For `0 < ξ ≤ 1`, `u ≥ 0`, `ε > 0`:
`ξ √(u log(e/u)) ≤ ε u + (1 + 1/(2ε)) ξ² log(e/ξ)`. -/
theorem young71_general {ξ u ε : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hu : 0 ≤ u) (hε : 0 < ε) :
    ξ * √(u * Real.log (Real.exp 1 / u)) ≤
      ε * u + (1 + 1 / (2 * ε)) * ξ ^ 2 * Real.log (Real.exp 1 / ξ) := by
  set L := Real.log (Real.exp 1 / ξ) with hL
  have hL1 : 1 ≤ L := one_le_log_exp_div hξ hξ1
  have hL0 : 0 < L := by linarith
  set s := √(2 * u * L) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 2 * u * L := Real.sq_sqrt (by positivity)
  -- `√(u log(e/u)) ≤ s + ξ`
  have h2 : √(u * Real.log (Real.exp 1 / u)) ≤ s + ξ := by
    calc √(u * Real.log (Real.exp 1 / u)) ≤ √(2 * u * L + ξ ^ 2) :=
          Real.sqrt_le_sqrt (mul_log_exp_div_le hξ hu)
      _ ≤ s + √(ξ ^ 2) := sqrt_add_le_of_nonneg (by positivity)
      _ = s + ξ := by rw [Real.sqrt_sq hξ.le]
  -- quadratic Young: `ξ s ≤ ε u + ξ² L / (2ε)`
  have h3 : ξ * s ≤ ε * u + ξ ^ 2 * L / (2 * ε) := by
    have hpos : 0 < 2 * ε * L := by positivity
    have hexp : (ε * u + ξ ^ 2 * L / (2 * ε)) * (2 * ε * L) = ε ^ 2 * s ^ 2 + ξ ^ 2 * L ^ 2 := by
      rw [hs2]; field_simp
    have key : ξ * s * (2 * ε * L) ≤ (ε * u + ξ ^ 2 * L / (2 * ε)) * (2 * ε * L) := by
      rw [hexp]; nlinarith [sq_nonneg (ε * s - ξ * L)]
    exact le_of_mul_le_mul_right key hpos
  have hξ2L : ξ ^ 2 ≤ ξ ^ 2 * L := le_mul_of_one_le_right (by positivity) hL1
  calc ξ * √(u * Real.log (Real.exp 1 / u)) ≤ ξ * (s + ξ) := mul_le_mul_of_nonneg_left h2 hξ.le
    _ = ξ * s + ξ ^ 2 := by ring
    _ ≤ ε * u + ξ ^ 2 * L / (2 * ε) + ξ ^ 2 * L := by linarith
    _ = ε * u + (1 + 1 / (2 * ε)) * ξ ^ 2 * L := by field_simp; ring

/-- **G (7.1).** For every `ε > 0` there is `C_ε < ∞` such that, for `0 < ξ < 1/2` and `0 ≤ u ≤ 1/2`,
`ξ √(u log(e/u)) ≤ ε u + C_ε ξ² log(e/ξ)`. -/
theorem young71 : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ ξ : ℝ, 0 < ξ → ξ < 1 / 2 → ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 →
    ξ * √(u * Real.log (Real.exp 1 / u)) ≤ ε * u + C * ξ ^ 2 * Real.log (Real.exp 1 / ξ) :=
  fun ε hε => ⟨1 + 1 / (2 * ε), fun ξ hξ hξ2 u hu _ =>
    young71_general hξ (by linarith) hu hε⟩

/-- **G (7.2)**, uniform form. With `L = log(e/ξ)`, `ω = ξ L² + ℓ log(e/ℓ)`, `δ = ξ^{2/3}`, `S = δ + √ℓ`: there is `C`
such that for all `0 < ξ ≤ 1`, `ℓ ≥ 0`, `m ≥ 0`: `ξ √(m + ω) + ℓ + ξ² ≤ C (ξ √m + S²)`. -/
theorem young72 : ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∀ ℓ m : ℝ, 0 ≤ ℓ → 0 ≤ m →
    ξ * √(m + (ξ * Real.log (Real.exp 1 / ξ) ^ 2 + ℓ * Real.log (Real.exp 1 / ℓ))) + ℓ + ξ ^ 2 ≤
      C * (ξ * √m + (ξ ^ ((2 : ℝ) / 3) + √ℓ) ^ 2) := by
  refine ⟨19, by norm_num, fun ξ hξ hξ1 ℓ m hℓ hm => ?_⟩
  set L := Real.log (Real.exp 1 / ξ) with hL
  have hL1 : 1 ≤ L := one_le_log_exp_div hξ hξ1
  -- `a = ξ^{1/6}`
  set a : ℝ := ξ ^ ((1 : ℝ) / 6) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hξ _
  have ha1 : a ≤ 1 := Real.rpow_le_one hξ.le hξ1 (by norm_num)
  have hpow : ∀ k : ℕ, a ^ k = ξ ^ ((k : ℝ) / 6) := by
    intro k
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hξ.le]
    congr 1; ring
  have hξa : ξ = a ^ 6 := by rw [hpow]; norm_num
  have hsqrtξ : √ξ = a ^ 3 := by
    rw [hpow, Real.sqrt_eq_rpow]; norm_num
  have hδ : ξ ^ ((2 : ℝ) / 3) = a ^ 4 := by rw [hpow]; norm_num
  -- `a L ≤ 7`
  have haL : a * L ≤ 7 := by
    have hlog : Real.log ξ⁻¹ ≤ (ξ⁻¹) ^ ((1 : ℝ) / 6) / (1 / 6) :=
      Real.log_le_rpow_div (by positivity) (by norm_num)
    have hinv : a * (ξ⁻¹) ^ ((1 : ℝ) / 6) = 1 := by
      rw [ha, Real.inv_rpow hξ.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hξ _).ne']
    have hLeq : L = 1 + Real.log ξ⁻¹ := by
      rw [hL, Real.log_div (Real.exp_pos 1).ne' hξ.ne', Real.log_exp, Real.log_inv]; ring
    rw [hLeq, mul_add, mul_one]
    have : a * Real.log ξ⁻¹ ≤ 6 := by
      calc a * Real.log ξ⁻¹ ≤ a * ((ξ⁻¹) ^ ((1 : ℝ) / 6) / (1 / 6)) := mul_le_mul_of_nonneg_left hlog ha0.le
        _ = 6 := by rw [div_eq_mul_inv, ← mul_assoc, hinv]; norm_num
    linarith
  -- the three error terms
  have hω1 : √(ξ * L ^ 2) = a ^ 3 * L := by
    rw [Real.sqrt_mul hξ.le, Real.sqrt_sq (by linarith), hsqrtξ]
  have hy := young71_general hξ hξ1 hℓ (ε := 1) one_pos
  have hsq : √(m + (ξ * L ^ 2 + ℓ * Real.log (Real.exp 1 / ℓ))) ≤
      √m + a ^ 3 * L + √(ℓ * Real.log (Real.exp 1 / ℓ)) := by
    calc √(m + (ξ * L ^ 2 + ℓ * Real.log (Real.exp 1 / ℓ)))
        ≤ √m + √(ξ * L ^ 2 + ℓ * Real.log (Real.exp 1 / ℓ)) := sqrt_add_le_of_nonneg hm
      _ ≤ √m + (√(ξ * L ^ 2) + √(ℓ * Real.log (Real.exp 1 / ℓ))) := by
          gcongr; exact sqrt_add_le_of_nonneg (by positivity)
      _ = √m + a ^ 3 * L + √(ℓ * Real.log (Real.exp 1 / ℓ)) := by rw [hω1]; ring
  have hsℓ : 0 ≤ √ℓ := Real.sqrt_nonneg _
  have hsm : 0 ≤ √m := Real.sqrt_nonneg _
  have hℓsq : √ℓ ^ 2 = ℓ := Real.sq_sqrt hℓ
  rw [hδ]
  -- bounds on powers of `a`
  have h9 : a ^ 9 * L ≤ 7 * a ^ 8 := by
    have : a ^ 9 * L = a ^ 8 * (a * L) := by ring
    rw [this]; nlinarith [pow_pos ha0 8]
  have h12 : a ^ 12 * L ≤ 7 * a ^ 8 := by
    have e : a ^ 12 * L = a ^ 8 * (a ^ 3 * (a * L)) := by ring
    have h3 : a ^ 3 ≤ 1 := pow_le_one₀ ha0.le ha1
    have : a ^ 3 * (a * L) ≤ 7 := by
      calc a ^ 3 * (a * L) ≤ 1 * (a * L) :=
            mul_le_mul_of_nonneg_right h3 (by nlinarith)
        _ ≤ 7 := by linarith
    rw [e]; nlinarith [pow_pos ha0 8]
  have h12' : a ^ 12 ≤ a ^ 8 := pow_le_pow_of_le_one ha0.le ha1 (by norm_num)
  have hξ2 : ξ ^ 2 = a ^ 12 := by rw [hξa]; ring
  rw [hξ2] at hy
  have hy' : ξ * √(ℓ * Real.log (Real.exp 1 / ℓ)) ≤ ℓ + 3 / 2 * (a ^ 12 * L) := by
    have : (1 : ℝ) * ℓ + (1 + 1 / (2 * 1)) * a ^ 12 * L = ℓ + 3 / 2 * (a ^ 12 * L) := by ring
    linarith
  have hmain : ξ * √(m + (ξ * L ^ 2 + ℓ * Real.log (Real.exp 1 / ℓ))) ≤
      ξ * √m + a ^ 9 * L + (ℓ + 3 / 2 * (a ^ 12 * L)) := by
    calc ξ * √(m + (ξ * L ^ 2 + ℓ * Real.log (Real.exp 1 / ℓ)))
        ≤ ξ * (√m + a ^ 3 * L + √(ℓ * Real.log (Real.exp 1 / ℓ))) :=
          mul_le_mul_of_nonneg_left hsq hξ.le
      _ = ξ * √m + a ^ 9 * L + ξ * √(ℓ * Real.log (Real.exp 1 / ℓ)) := by
          rw [hξa]; ring
      _ ≤ ξ * √m + a ^ 9 * L + (ℓ + 3 / 2 * (a ^ 12 * L)) := by linarith
  rw [hξ2]
  have hS : a ^ 8 + ℓ ≤ (a ^ 4 + √ℓ) ^ 2 := by
    nlinarith [mul_nonneg (pow_pos ha0 4).le hsℓ]
  have hξm : 0 ≤ ξ * √m := mul_nonneg hξ.le hsm
  nlinarith

/-- **G2-P7a. Lemma 7.1 of G**: (7.1) for every `ε > 0` with a constant `C_ε`, and (7.2) with one constant `C`
(for every `0 < ξ ≤ 1`, `ℓ ≥ 0`, `m ≥ 0`; in particular "for sufficiently small ξ"). -/
theorem lemma71_young :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ ξ : ℝ, 0 < ξ → ξ < 1 / 2 → ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 →
      ξ * √(u * Real.log (Real.exp 1 / u)) ≤ ε * u + C * ξ ^ 2 * Real.log (Real.exp 1 / ξ)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∀ ℓ m : ℝ, 0 ≤ ℓ → 0 ≤ m →
      ξ * √(m + (ξ * Real.log (Real.exp 1 / ξ) ^ 2 + ℓ * Real.log (Real.exp 1 / ℓ))) + ℓ + ξ ^ 2 ≤
        C * (ξ * √m + (ξ ^ ((2 : ℝ) / 3) + √ℓ) ^ 2)) :=
  ⟨young71, young72⟩

end SmallParameterAllDim.G
