import SmallParameterAllDim.R2.Continuum.Canonical
import HigherDimLQGContinuity.Param.Lipschitz
import HigherDimLQGContinuity.Param.Interval

/-!
# Parameter windows and the moment split (packet RB-FAT2, part 3)

* `exists_gamma_window`: a window `(0, ξ*]` of planar Weyl parameters whose `γ` (with `ξ_γ = ξ`) lies in a prescribed
  `(0, γ*]`; from `|ϕ(ξ) - 1| ≤ 2ξ` (`phiXi_lipschitz` at `d = 2`) and `distExp 2 ξ_γ = 2/γ + γ/2`, `γ ≤ 4ξ` for `ξ ≤ 1/6`.
* `lintegral_exp_mul_le`: `∫ e^{t X} F(pinG) dP ≤ e^{2 t² Var X} + ∫ F² d normGFFLaw` (the elementary `ab ≤ a² + b²`, so
  no measurability of the second factor on `DistRd 2` is needed beyond that of `F`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace SmallParameterAllDim.R2.Continuum

open HigherDimLFPP (Rd e₁ cToR2)
open HigherDimLQGMetric (DistRd ContMetric normLGFLaw IsStrongExpMetric distExp)
open HigherDimLQGContinuity (phiXi)

/-- `1 - 2ξ ≤ ϕ(ξ) = ξ Q(ξ) ≤ 1 + 2ξ` in the plane. -/
theorem phiXi_two_bounds {ξ : ℝ} (hξ : 0 < ξ) :
    1 - 2 * ξ ≤ ξ * distExp 2 ξ ∧ ξ * distExp 2 ξ ≤ 1 + 2 * ξ := by
  have h := HigherDimLQGContinuity.phiXi_lipschitz (d := 2) le_rfl ξ 0
  rw [HigherDimLQGContinuity.phiXi_zero, HigherDimLQGContinuity.phiXi_of_pos hξ, sub_zero,
    abs_of_pos hξ, SmallParameterAllDim.sqrt_two_mul_two] at h
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

/-- For `ξ ≤ 1/6` with `ξ = ξ_γ`, `γ < 4ξ`. -/
theorem gamma_lt_four_mul {γ : ℝ} (h0 : 0 < γ) (h2 : γ < 2) (hξ : LQGMetric.xiGamma γ ≤ 1 / 6) :
    γ < 4 * LQGMetric.xiGamma γ := by
  set ξ := LQGMetric.xiGamma γ
  have hξ0 : 0 < ξ := LQGMetric.DG.xiGamma_pos h0
  have hb := (phiXi_two_bounds hξ0).1
  rw [SmallParameterAllDim.distExp_two_xiGamma γ h0 h2] at hb
  -- `1 - 2ξ ≤ ξ (2/γ + γ/2)`, multiply by `γ > 0`
  have hb' : γ * (1 - 2 * ξ) ≤ 2 * ξ + ξ * γ ^ 2 / 2 := by
    have := mul_le_mul_of_nonneg_left hb h0.le
    have e : γ * (ξ * (2 / γ + γ / 2)) = 2 * ξ + ξ * γ ^ 2 / 2 := by field_simp
    linarith
  nlinarith [mul_pos hξ0 h0]

/-- **The window.** For every `γ* > 0` there is `ξ* > 0` such that every `ξ ∈ (0, ξ*]` is `ξ_γ` for some
`γ ∈ (0, γ*]`, `γ < 2`. -/
theorem exists_gamma_window {γs : ℝ} (hγs : 0 < γs) :
    ∃ ξs : ℝ, 0 < ξs ∧ ξs ≤ 1 / 6 ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξs,
      ∃ γ : ℝ, 0 < γ ∧ γ ≤ γs ∧ γ < 2 ∧ LQGMetric.xiGamma γ = ξ := by
  have hc := HigherDimLQGContinuity.xiCrit_pos (d := 2) le_rfl
  refine ⟨min (min (HigherDimLQGContinuity.xiCrit 2 / 2) (1 / 6)) (γs / 4), by positivity,
    (min_le_left _ _).trans (min_le_right _ _), fun ξ hξ => ?_⟩
  have h1 : ξ ≤ HigherDimLQGContinuity.xiCrit 2 / 2 := hξ.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h6 : ξ ≤ 1 / 6 := hξ.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h4 : ξ ≤ γs / 4 := hξ.2.trans (min_le_right _ _)
  obtain ⟨γ, h0, h2, rfl⟩ := SmallParameterAllDim.exists_xiGamma_eq ⟨hξ.1, by linarith⟩
  exact ⟨γ, h0, by linarith [gamma_lt_four_mul h0 h2 h6], h2, rfl⟩

/-! ## The moment split -/

theorem mul_le_sq_add_sq (a b : ℝ≥0∞) : a * b ≤ a ^ 2 + b ^ 2 := by
  rcases le_total a b with h | h
  · calc a * b ≤ b * b := by gcongr
      _ = b ^ 2 := (sq b).symm
      _ ≤ a ^ 2 + b ^ 2 := le_add_self
  · calc a * b ≤ a * a := by gcongr
      _ = a ^ 2 := (sq a).symm
      _ ≤ a ^ 2 + b ^ 2 := le_self_add

/-- The Gaussian factor: `∫ e^{2 t X} = e^{2 t² Var X}`. -/
theorem lintegral_exp_pinX (t : ℝ) :
    ∫⁻ g, ENNReal.ofReal (Real.exp (t * pinX g)) ∂(normLGFLaw 2) =
      ENNReal.ofReal (Real.exp (Var[pinX; normLGFLaw 2] * t ^ 2 / 2)) := by
  obtain ⟨hint, heq⟩ := integral_exp_mul_pinX t
  rw [← heq, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le)]

/-- **The moment split.** For a measurable `F ≥ 0` on `𝒟'(ℂ)` and a real `t`:
`∫ e^{t X(g)} F(pinG g) d normLGFLaw 2 ≤ e^{2 t² Var X} + ∫ F² d normGFFLaw`. -/
theorem lintegral_exp_mul_le {F : LQGMetric.DistC → ℝ≥0∞} (hF : Measurable F) (t : ℝ) :
    ∫⁻ g, ENNReal.ofReal (Real.exp (t * pinX g)) * F (pinG g) ∂(normLGFLaw 2) ≤
      ENNReal.ofReal (Real.exp (2 * Var[pinX; normLGFLaw 2] * t ^ 2)) +
        ∫⁻ h, F h ^ 2 ∂LQGMetric.normGFFLaw := by
  have hmeas : Measurable fun g => ENNReal.ofReal (Real.exp (t * pinX g)) ^ 2 :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_pinX.const_mul t))).pow_const 2
  calc ∫⁻ g, ENNReal.ofReal (Real.exp (t * pinX g)) * F (pinG g) ∂(normLGFLaw 2)
      ≤ ∫⁻ g, (ENNReal.ofReal (Real.exp (t * pinX g)) ^ 2 + F (pinG g) ^ 2) ∂(normLGFLaw 2) :=
        lintegral_mono fun g => mul_le_sq_add_sq _ _
    _ = (∫⁻ g, ENNReal.ofReal (Real.exp (t * pinX g)) ^ 2 ∂(normLGFLaw 2)) +
          ∫⁻ g, F (pinG g) ^ 2 ∂(normLGFLaw 2) := lintegral_add_left hmeas _
    _ = ENNReal.ofReal (Real.exp (2 * Var[pinX; normLGFLaw 2] * t ^ 2)) +
          ∫⁻ h, F h ^ 2 ∂LQGMetric.normGFFLaw := by
        congr 1
        · have e : ∀ g, ENNReal.ofReal (Real.exp (t * pinX g)) ^ 2 =
              ENNReal.ofReal (Real.exp ((2 * t) * pinX g)) := fun g => by
            rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
            congr 2; push_cast; ring
          simp_rw [e]
          rw [lintegral_exp_pinX]
          congr 2; ring
        · exact lintegral_comp_pinG (hF.pow_const 2)

/-- `x^r ≤ 1 + x^p` for `0 ≤ r ≤ p`. -/
theorem rpow_le_one_add_rpow (x : ℝ≥0∞) {r p : ℝ} (hr : 0 ≤ r) (hrp : r ≤ p) : x ^ r ≤ 1 + x ^ p := by
  rcases le_total x 1 with h | h
  · exact (ENNReal.rpow_le_one h hr).trans le_self_add
  · exact (ENNReal.rpow_le_rpow_of_exponent_le h hrp).trans le_add_self

end SmallParameterAllDim.R2.Continuum
