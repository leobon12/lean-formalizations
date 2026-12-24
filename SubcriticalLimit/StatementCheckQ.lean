import SubcriticalLimit.StatementDefs
import AllChargeCovariance.StatementCheckMetric
import HigherDimLQGContinuity.Param.Interval
import HigherDimLQGMetric.Main.ExponentBridge
import HigherDimLQGMetric.Frozen.DistExpSpec
import PositiveQMetric.Interfaces.I03Pinned

/-!
# Tests of `StatementDefs.lean`: the exponent `Q d ζ` and the critical parameter `zetaC d`

* `isDistanceExponent_iff`: `Q d ζ` is the only distance exponent. `Q_continuousOn`: `Q_d` is continuous on `(0,∞)`.
* `subcritical_iff`: `Q_d(ζ) > √(2d)` if and only if `ζ < c`, for `ζ > 0`. `zetaC_pos`, `zetaC_le`: `0 < c ≤ √(2d) - √(2d-2)`. **`Q_zetaC`: `Q_d(c) = √(2d)`**. `sqrt_le_Q`: `Q_d ≥ √(2d) > 0` on `(0, c]`.
* `Q_eq_assemblyQ`: `Q_d(ζ)` is the exponent (2.9) of `PositiveQMetric`, of any sign, for every mollifier. `Q_eq_setCharge`: if it is positive, it is the set-to-set charge.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric AllChargeCovariance
open HigherDimLQGMetric (distExp)

namespace SubcriticalLimit.ST

variable {d : ℕ}

theorem isDistanceExponent_iff (hd : 2 ≤ d) {ζ : ℝ} (hζ : 0 < ζ) (q : ℝ) : HigherDimLQGMetric.IsDistanceExponent d ζ q ↔ q = Q d ζ :=
  HigherDimLQGMetric.distExp_spec_impl d hd ζ hζ q

theorem Q_continuousOn (hd : 2 ≤ d) : ContinuousOn (Q d) (Ioi 0) := HigherDimLQGContinuity.distExp_continuousOn hd

/-- The critical parameter is the one of `HigherDimLQGContinuity`. -/
theorem zetaC_eq_xiCrit (d : ℕ) : zetaC d = HigherDimLQGContinuity.xiCrit d := rfl

theorem zetaC_pos (hd : 2 ≤ d) : 0 < zetaC d := HigherDimLQGContinuity.xiCrit_pos hd

theorem zetaC_le (hd : 2 ≤ d) : zetaC d ≤ √(2 * d) - √(2 * d - 2) := HigherDimLQGContinuity.xiCrit_le hd

theorem subcritical_iff (hd : 2 ≤ d) {ζ : ℝ} (hζ : 0 < ζ) : √(2 * d) < Q d ζ ↔ ζ < zetaC d := HigherDimLQGContinuity.sqrt_lt_distExp_iff hd hζ

/-- **`Q_d(c) = √(2d)`**, page 1. -/
theorem Q_zetaC (hd : 2 ≤ d) : Q d (zetaC d) = √(2 * d) := HigherDimLQGContinuity.distExp_xiCrit hd

theorem sqrt_le_Q (hd : 2 ≤ d) {ζ : ℝ} (hζ : ζ ∈ Ioc 0 (zetaC d)) : √(2 * d) ≤ Q d ζ := by
  rcases hζ.2.lt_or_eq with h | h
  · exact ((subcritical_iff hd hζ.1).2 h).le
  · rw [h, Q_zetaC hd]

theorem Q_pos (hd : 2 ≤ d) {ζ : ℝ} (hζ : ζ ∈ Ioc 0 (zetaC d)) : 0 < Q d ζ := by
  have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  exact (Real.sqrt_pos.2 (by positivity)).trans_le (sqrt_le_Q hd hζ)

/-- The range of `θ` in the theorems is not empty. -/
theorem thetaRange_nonempty (hd : 2 ≤ d) : (Ioo 0 (zetaC d / (2 * √(2 * d)))).Nonempty := by
  have h0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h1 : 0 < √(2 * d : ℝ) := Real.sqrt_pos.2 (by positivity)
  exact nonempty_Ioo.2 (div_pos (zetaC_pos hd) (by positivity))

/-- **`Q_d(ζ)` is the exponent of `PositiveQMetric`** ((2.9) of [1]), for every mollifier and every sign. -/
theorem Q_eq_assemblyQ (p : Assembly.Parameters) (K : NoiseKernel p.d) : Q p.d p.ξ.1 = Assembly.Q p := by
  have hd : 2 ≤ p.d := by have := p.dimension; omega
  obtain ⟨Ω, _, P, W, Y, hY⟩ := exists_dyadicRealization (by omega) K
  have h1 := HigherDimLQGMetric.l10a_isDGZExponent_of_isKernelExponent hd K.2 (HigherDimLQGMetric.l10a_distExp_isKernelExponent hd K.2 p.ξ.2) Ω P W Y hY
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have h2 := Interfaces.i03_pointIdent_holds p K hY (-(1 - p.ξ.1 * Q p.d p.ξ.1)) (by
    have h3 := h1.div_const (Real.log 2)
    rw [mul_div_cancel_right₀ _ hl] at h3
    refine h3.congr fun n => ?_
    rw [div_right_comm]; rfl)
  rw [← h2]
  have := p.ξ.2.ne'
  field_simp
  ring

/-- **`Q_d(ζ)` is the set-to-set charge** when it is positive, in particular on `(0, c]`. -/
theorem Q_eq_setCharge (hd : 3 ≤ d) (K : NoiseKernel d) {ζ : ℝ} (hζ : 0 < ζ) (hQ : 0 < Q d ζ) : Q d ζ = setCharge K ζ := by
  let p : Assembly.Parameters := ⟨d, hd, ⟨ζ, hζ⟩, s07Mollifier d⟩
  have h1 : Q d ζ = Assembly.Q p := Q_eq_assemblyQ p K
  have h2 : 0 < setCharge K ζ := (AllChargeCovariance.ST.setCharge_pos_iff p K).2 (h1 ▸ hQ)
  rw [h1, AllChargeCovariance.ST.setCharge_eq_Q p K h2]

end SubcriticalLimit.ST
