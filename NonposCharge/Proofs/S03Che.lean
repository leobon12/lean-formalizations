import NonposCharge.Proofs.S03Inv

/-!
# Lemma 3.5 (`lem:cheap`): a cheap crossing with positive probability

`X = a_t/T_t` has mean one and `E X² ≤ C`. In place of the Cauchy-Schwarz inequality: `X ≤ 1/2 + X²/(4C) + C 1{X ≥ 1/2}`, hence `P[X ≥ 1/2] ≥ 1/(4C)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ} [NeZero d]

/-- **Lemma 3.5** (`lem:cheap`). -/
theorem cheap_crossing (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ p : ℝ, 0 < p ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0),
      ENNReal.ofReal p ≤ P {ω | S.T ξ t ω ≤ ENNReal.ofReal (2 * S.a ξ t)} := by
  obtain ⟨C, hC, hmom⟩ := inverse_moments hd K hξ 2 two_pos
  refine ⟨1 / (4 * C), by positivity, fun {Ω} _ {P} S t => ?_⟩
  have := S.isProbabilityMeasure
  have ha := S.a_pos hξ t
  set A : Set Ω := {ω | S.T ξ t ω ≤ ENNReal.ofReal (2 * S.a ξ t)} with hA
  have hAm : MeasurableSet A := measurableSet_le (S.measurable_T ξ t) measurable_const
  set Y : Ω → ℝ≥0∞ := fun ω => (S.T ξ t ω / ENNReal.ofReal (S.a ξ t)) ^ (-2 : ℝ) with hY
  have hYm : Measurable Y := ((S.measurable_T ξ t).div_const _).pow_const _
  -- the mean of `a_t/T_t` is one
  have hmean : ∫⁻ ω, ENNReal.ofReal (S.a ξ t) * (S.T ξ t ω)⁻¹ ∂P = 1 := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h0 := S.lintegral_inv_T_ne_zero ξ t
    have h1 := S.lintegral_inv_T_ne_top hξ t
    rw [Setup.a, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 h0), ENNReal.inv_mul_cancel h0 h1]
  -- the pointwise inequality
  have hpt : ∀ ω, ENNReal.ofReal (S.a ξ t) * (S.T ξ t ω)⁻¹ ≤
      ENNReal.ofReal (1 / 2) + (ENNReal.ofReal (1 / (4 * C)) * Y ω + A.indicator (fun _ => ENNReal.ofReal C) ω) := fun ω => by
    have hτ : 0 < (S.T ξ t ω).toReal := ENNReal.toReal_pos (S.T_pos ξ t ω).ne' (S.T_lt_top ξ t ω).ne
    have hT : S.T ξ t ω = ENNReal.ofReal (S.T ξ t ω).toReal := (ENNReal.ofReal_toReal (S.T_lt_top ξ t ω).ne).symm
    set τ := (S.T ξ t ω).toReal
    set x := S.a ξ t / τ with hx
    have hx0 : 0 < x := div_pos ha hτ
    have hX : ENNReal.ofReal (S.a ξ t) * (S.T ξ t ω)⁻¹ = ENNReal.ofReal x := by
      rw [hT, ← ENNReal.ofReal_inv_of_pos hτ, ← ENNReal.ofReal_mul ha.le, hx, div_eq_mul_inv]
    have hYx : Y ω = ENNReal.ofReal (x ^ 2) := by
      simp only [hY]
      rw [hT, ← ENNReal.ofReal_div_of_pos ha, ENNReal.ofReal_rpow_of_pos (div_pos hτ ha), Real.rpow_neg (div_pos hτ ha).le,
        ← Real.inv_rpow (div_pos hτ ha).le, inv_div, Real.rpow_two]
    rw [hX, hYx, ← ENNReal.ofReal_mul (by positivity)]
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω, ← ENNReal.ofReal_add (by positivity) hC.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h : 1 / (4 * C) * x ^ 2 + C - x = (x - 2 * C) ^ 2 / (4 * C) := by field_simp; ring
      have h' : 0 ≤ (x - 2 * C) ^ 2 / (4 * C) := by positivity
      linarith
    · have h1 : 2 * S.a ξ t < τ := by
        have h2 : ENNReal.ofReal (2 * S.a ξ t) < S.T ξ t ω := not_le.1 hω
        rw [hT] at h2
        exact (ENNReal.ofReal_lt_ofReal_iff hτ).1 h2
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_self_add
      rw [hx, div_le_iff₀ hτ]
      linarith
  have hint := lintegral_mono (μ := P) hpt
  rw [hmean, lintegral_add_left measurable_const, lintegral_add_left (hYm.const_mul _), lintegral_const_mul _ hYm,
    lintegral_indicator_const hAm, lintegral_const, measure_univ, mul_one] at hint
  have h2 : ENNReal.ofReal (1 / (4 * C)) * ∫⁻ ω, Y ω ∂P ≤ ENNReal.ofReal (1 / 4) := by
    refine (mul_le_mul_right (hmom S t) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by field_simp; exact le_rfl)
  have h3 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 2) + (ENNReal.ofReal (1 / 4) + ENNReal.ofReal C * P A) := hint.trans (by gcongr)
  have hPA : P A = ENNReal.ofReal (P A).toReal := (ENNReal.ofReal_toReal (measure_ne_top P A)).symm
  rw [hPA, ← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_one] at h3
  have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  rw [hPA]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ (by positivity)]
  linarith

end NonposCharge.Proofs
