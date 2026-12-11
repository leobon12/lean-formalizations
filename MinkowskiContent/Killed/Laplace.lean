import MinkowskiContent.Killed.Defs
import QuantumZipper.Proofs.Probability.Williams.GaussKernel

/-!
# The real Laplace transform of the heat kernel (blueprint C, node K3)

Source: [MC] §10, (10.1), §11 (Lemma 11.1); blueprint `blueprint/C.md` §C.K, node **K3**.

* `integral_exp_mul_heatDens`: `∫_0^∞ e^{-δ²t/2} p_t(v) dt = e^{-δ|v|}/δ` (`δ > 0`, every `v ∈ ℝ`);
* `integral_exp_mul_killedDens`: `∫_0^∞ e^{-δ²t/2} p⁺_t(y,z) dt = R_δ(y,z)` (`y, z ≥ 0`);
* `integral_exp_mul_killedDriftDens`: `∫_0^∞ e^{dt} p^{Q,+}_t(y,z) dt = e^{Q(z-y)} R_δ(y,z)` when `Q² - 2d = δ²`;
* the `ℝ≥0∞` (`lintegral`) forms and integrability of all three integrands.

Proof (blueprint K3): QuantumZipper's occupation density `occDens 1 δ y = ∫_0^∞ (2πm)^{-1/2} e^{-(y-δm)²/(2m)} dm`
equals `1/δ` for `y ≥ 0` (`occDens_eq_inv_mu`, `occDens_zero_eq_inv_mu`), and `(y-δm)² = y² - 2δmy + δ²m²`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Real MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace MinkowskiContent.Killed

/-- The integrand of QuantumZipper's occupation density, rewritten with the heat kernel. -/
theorem gaussianPDFReal_occVar_eq (δ : ℝ) {m : ℝ} (hm : 0 < m) (y : ℝ) :
    gaussianPDFReal (δ * m) (QuantumZipper.Williams.occVar 1 m) y =
      exp (δ * y) * (exp (-(δ ^ 2 * m / 2)) * heatDens m y) := by
  rw [gaussianPDFReal, QuantumZipper.Williams.coe_occVar 1 hm.le, heatDens, one_pow, one_mul]
  have e : -(y - δ * m) ^ 2 / (2 * m) = δ * y + (-(δ ^ 2 * m / 2) + -y ^ 2 / (2 * m)) := by
    field_simp
    ring
  rw [e, exp_add, exp_add]
  ring

/-- **K3** (blueprint C): `∫_0^∞ e^{-δ²t/2} p_t(v) dt = e^{-δ|v|}/δ` for `δ > 0` and every real `v`. -/
theorem integral_exp_mul_heatDens {δ : ℝ} (hδ : 0 < δ) (v : ℝ) :
    ∫ t in Ioi (0 : ℝ), exp (-(δ ^ 2 * t / 2)) * heatDens t v = exp (-(δ * |v|)) / δ := by
  have key : ∀ y : ℝ, 0 ≤ y →
      ∫ t in Ioi (0 : ℝ), exp (-(δ ^ 2 * t / 2)) * heatDens t y = exp (-(δ * y)) / δ := by
    intro y hy
    have hocc : QuantumZipper.Williams.occDens 1 δ y = 1 / δ := by
      rcases hy.lt_or_eq with hy | hy
      · exact QuantumZipper.Williams.occDens_eq_inv_mu one_pos hδ hy
      · rw [← hy]
        exact QuantumZipper.Williams.occDens_zero_eq_inv_mu one_pos hδ
    have h2 : QuantumZipper.Williams.occDens 1 δ y =
        exp (δ * y) * ∫ t in Ioi (0 : ℝ), exp (-(δ ^ 2 * t / 2)) * heatDens t y := by
      rw [QuantumZipper.Williams.occDens, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun t ht => gaussianPDFReal_occVar_eq δ ht y
    rw [hocc] at h2
    have he : exp (-(δ * y)) * exp (δ * y) = 1 := by rw [← exp_add]; simp
    calc ∫ t in Ioi (0 : ℝ), exp (-(δ ^ 2 * t / 2)) * heatDens t y
        = exp (-(δ * y)) * (exp (δ * y) * ∫ t in Ioi (0 : ℝ), exp (-(δ ^ 2 * t / 2)) * heatDens t y) := by
          rw [← mul_assoc, he, one_mul]
      _ = exp (-(δ * y)) / δ := by rw [← h2]; ring
  have e : (fun t => exp (-(δ ^ 2 * t / 2)) * heatDens t v) = fun t => exp (-(δ ^ 2 * t / 2)) * heatDens t |v| := by
    funext t; rw [heatDens_abs]
  rw [e]
  exact key |v| (abs_nonneg v)

theorem integrableOn_exp_mul_heatDens {δ : ℝ} (hδ : 0 < δ) (v : ℝ) :
    IntegrableOn (fun t => exp (-(δ ^ 2 * t / 2)) * heatDens t v) (Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_exp_mul_heatDens hδ v]
  exact (div_pos (exp_pos _) hδ).ne'

/-- `ℝ≥0∞` form of **K3**. -/
theorem lintegral_exp_mul_heatDens {δ : ℝ} (hδ : 0 < δ) (v : ℝ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (exp (-(δ ^ 2 * t / 2)) * heatDens t v) =
      ENNReal.ofReal (exp (-(δ * |v|)) / δ) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_heatDens hδ v)
    (ae_of_all _ fun t => mul_nonneg (exp_pos _).le (heatDens_nonneg _ _)), integral_exp_mul_heatDens hδ v]

theorem integrableOn_exp_mul_killedDens {δ : ℝ} (hδ : 0 < δ) (y z : ℝ) :
    IntegrableOn (fun t => exp (-(δ ^ 2 * t / 2)) * killedDens t y z) (Ioi 0) := by
  have e : (fun t => exp (-(δ ^ 2 * t / 2)) * killedDens t y z) =
      fun t => exp (-(δ ^ 2 * t / 2)) * heatDens t (z - y) - exp (-(δ ^ 2 * t / 2)) * heatDens t (z + y) := by
    funext t; rw [killedDens, mul_sub]
  rw [e]
  exact (integrableOn_exp_mul_heatDens hδ _).sub (integrableOn_exp_mul_heatDens hδ _)

/-- **K3, killed form** (blueprint C): `∫_0^∞ e^{-δ²t/2} p⁺_t(y,z) dt = R_δ(y,z)` for `y, z ≥ 0`. -/
theorem integral_exp_mul_killedDens {δ : ℝ} (hδ : 0 < δ) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ∫ t in Ioi (0 : ℝ), exp (-(δ ^ 2 * t / 2)) * killedDens t y z = resolventR δ y z := by
  have e : (fun t => exp (-(δ ^ 2 * t / 2)) * killedDens t y z) =
      fun t => exp (-(δ ^ 2 * t / 2)) * heatDens t (z - y) - exp (-(δ ^ 2 * t / 2)) * heatDens t (z + y) := by
    funext t; rw [killedDens, mul_sub]
  rw [e, integral_sub (integrableOn_exp_mul_heatDens hδ _) (integrableOn_exp_mul_heatDens hδ _),
    integral_exp_mul_heatDens hδ, integral_exp_mul_heatDens hδ, abs_of_nonneg (add_nonneg hz hy), resolventR,
    sub_div]

theorem lintegral_exp_mul_killedDens {δ : ℝ} (hδ : 0 < δ) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (exp (-(δ ^ 2 * t / 2)) * killedDens t y z) =
      ENNReal.ofReal (resolventR δ y z) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_killedDens hδ y z)
    (ae_of_all _ fun t => mul_nonneg (exp_pos _).le (killedDens_nonneg _ hy hz)), integral_exp_mul_killedDens hδ hy hz]

/-- `e^{dt} p^{Q,+}_t(y,z) = e^{Q(z-y)} e^{-δ²t/2} p⁺_t(y,z)` when `Q² - 2d = δ²`. -/
theorem exp_mul_killedDriftDens_eq {δ Q d : ℝ} (hQd : Q ^ 2 - 2 * d = δ ^ 2) (t y z : ℝ) :
    exp (d * t) * killedDriftDens Q t y z = exp (Q * (z - y)) * (exp (-(δ ^ 2 * t / 2)) * killedDens t y z) := by
  rw [killedDriftDens, ← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add]
  congr 2
  rw [← hQd]
  ring

theorem integrableOn_exp_mul_killedDriftDens {δ Q d : ℝ} (hδ : 0 < δ) (hQd : Q ^ 2 - 2 * d = δ ^ 2) (y z : ℝ) :
    IntegrableOn (fun t => exp (d * t) * killedDriftDens Q t y z) (Ioi 0) := by
  simp_rw [exp_mul_killedDriftDens_eq hQd]
  exact (integrableOn_exp_mul_killedDens hδ y z).const_mul _

/-- **K3, drifted form** (blueprint C): `∫_0^∞ e^{dt} p^{Q,+}_t(y,z) dt = e^{Q(z-y)} R_δ(y,z)` for `y, z ≥ 0`, when
`Q² - 2d = δ²`. -/
theorem integral_exp_mul_killedDriftDens {δ Q d : ℝ} (hδ : 0 < δ) (hQd : Q ^ 2 - 2 * d = δ ^ 2) {y z : ℝ}
    (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ∫ t in Ioi (0 : ℝ), exp (d * t) * killedDriftDens Q t y z = exp (Q * (z - y)) * resolventR δ y z := by
  simp_rw [exp_mul_killedDriftDens_eq hQd]
  rw [integral_const_mul, integral_exp_mul_killedDens hδ hy hz]

theorem lintegral_exp_mul_killedDriftDens {δ Q d : ℝ} (hδ : 0 < δ) (hQd : Q ^ 2 - 2 * d = δ ^ 2) {y z : ℝ}
    (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (exp (d * t) * killedDriftDens Q t y z) =
      ENNReal.ofReal (exp (Q * (z - y)) * resolventR δ y z) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_killedDriftDens hδ hQd y z)
    (ae_of_all _ fun t => mul_nonneg (exp_pos _).le (killedDriftDens_nonneg _ _ hy hz)),
    integral_exp_mul_killedDriftDens hδ hQd hy hz]

end MinkowskiContent.Killed
