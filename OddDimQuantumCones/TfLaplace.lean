import LBMHigherDim.Frozen.CopyQd
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The Laplace transform of `q_d` as a Gamma quotient

Lemma 4.2, that is (2.4), and the integrability in (4.9). The substitution `x = e^{-2t}` gives the
Beta integral. Everything holds for real `t`-integrals with `ℜ z > -2` and every `d ≥ 3`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Complex
open LBMHigherDim.Copy (qd)

namespace OddDimQuantumCones.Tf

/-- `t ↦ e^{-2t}` maps `(0, ∞)` onto `(0, 1)`. -/
theorem image_exp : (fun t : ℝ => Real.exp (-2 * t)) '' Ioi 0 = Ioo 0 1 := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht : 0 < t := ht
    exact ⟨Real.exp_pos _, Real.exp_zero ▸ Real.exp_lt_exp.2 (by linarith)⟩
  · rintro ⟨h0, h1⟩
    refine ⟨-(Real.log x) / 2, ?_, ?_⟩
    · have := Real.log_neg h0 h1
      show (0 : ℝ) < _
      linarith
    · show Real.exp (-2 * (-(Real.log x) / 2)) = x
      rw [show -2 * (-(Real.log x) / 2) = Real.log x by ring, Real.exp_log h0]

theorem injOn_exp : InjOn (fun t : ℝ => Real.exp (-2 * t)) (Ioi 0) := by
  intro a _ b _ h
  have := Real.exp_injective h
  linarith

theorem hasDeriv_exp (t : ℝ) :
    HasDerivWithinAt (fun t : ℝ => Real.exp (-2 * t)) (Real.exp (-2 * t) * (-2)) (Ioi 0) t := by
  have h : HasDerivAt (fun t : ℝ => -2 * t) (-2) t := by
    simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
  exact h.exp.hasDerivWithinAt

/-- The Beta integrand, with the factor `(d-2)/2`. -/
def betaFn (d : ℕ) (z : ℂ) (x : ℝ) : ℂ :=
  ((d : ℂ) - 2) / 2 * ((x : ℂ) ^ (1 + z / 2 - 1) * (1 - (x : ℂ)) ^ (((d : ℂ) - 2) / 2 - 1))

/-- The integrand after the substitution. -/
theorem subst_eq (d : ℕ) (z : ℂ) {t : ℝ} (ht : 0 < t) :
    |Real.exp (-2 * t) * (-2)| • betaFn d z (Real.exp (-2 * t)) = (qd d t : ℂ) * cexp (-(z * t)) := by
  have hlt : Real.exp (-2 * t) < 1 := Real.exp_zero ▸ Real.exp_lt_exp.2 (by linarith)
  have h1 : ((Real.exp (-2 * t) : ℝ) : ℂ) ^ (1 + z / 2 - 1) = cexp (-(z * t)) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 (Real.exp_pos _).ne'), ← ofReal_log (Real.exp_pos _).le,
      Real.log_exp]
    congr 1
    push_cast
    ring
  have h2 : (1 - ((Real.exp (-2 * t) : ℝ) : ℂ)) ^ (((d : ℂ) - 2) / 2 - 1) =
      (((1 - Real.exp (-2 * t)) ^ (((d : ℝ) - 4) / 2) : ℝ) : ℂ) := by
    rw [ofReal_cpow (by linarith)]
    congr 1 <;> push_cast <;> ring
  have h3 : |Real.exp (-2 * t) * (-2)| = 2 * Real.exp (-2 * t) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    norm_num [mul_comm]
  rw [betaFn, h1, h2, h3, real_smul, qd]
  simp only [ofReal_mul, ofReal_sub, ofReal_natCast, ofReal_ofNat]
  ring

theorem re_rho {d : ℕ} (hd : 3 ≤ d) : 0 < (((d : ℂ) - 2) / 2).re := by
  have : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h : ((d : ℂ) - 2) / 2 = (((d : ℝ) - 2) / 2 : ℝ) := by push_cast; rfl
  rw [h, ofReal_re]
  linarith

theorem re_s {z : ℂ} (hz : -2 < z.re) : 0 < (1 + z / 2).re := by
  have h : (z / 2).re = z.re / 2 := by simp
  rw [add_re, one_re, h]
  linarith

theorem integrableOn_betaFn {d : ℕ} (hd : 3 ≤ d) {z : ℂ} (hz : -2 < z.re) :
    IntegrableOn (betaFn d z) (Ioo 0 1) := by
  have h := betaIntegral_convergent (re_s hz) (re_rho hd)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h
  exact h.const_mul _

/-- `t ↦ q_d(t) e^{-zt}` is integrable on `(0, ∞)` for `ℜ z > -2`. -/
theorem integrableOn_qd_mul_cexp {d : ℕ} (hd : 3 ≤ d) {z : ℂ} (hz : -2 < z.re) :
    IntegrableOn (fun t : ℝ => (qd d t : ℂ) * cexp (-(z * t))) (Ioi 0) := by
  have h := integrableOn_betaFn hd hz
  rw [← image_exp, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun t _ => hasDeriv_exp t) injOn_exp] at h
  exact h.congr_fun (fun t ht => subst_eq d z ht) measurableSet_Ioi

/-- **(4.9).** `q_d ∈ L¹(0, ∞)`. -/
theorem integrableOn_qd {d : ℕ} (hd : 3 ≤ d) : IntegrableOn (qd d) (Ioi 0) := by
  have h := integrableOn_qd_mul_cexp hd (z := 0) (by simp)
  simpa using h.re

/-- The substitution `x = e^{-2t}`. -/
theorem integral_qd_mul_cexp_eq_beta (d : ℕ) (z : ℂ) :
    ∫ t in Ioi (0 : ℝ), (qd d t : ℂ) * cexp (-(z * t)) =
      ((d : ℂ) - 2) / 2 * betaIntegral (1 + z / 2) (((d : ℂ) - 2) / 2) := by
  rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul, ← image_exp,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi (fun t _ => hasDeriv_exp t) injOn_exp]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht => (subst_eq d z ht).symm

/-- **(1.7).** The Laplace transform: `∫_0^∞ q_d(t) e^{-zt} dt = Γ(d/2) Γ(1 + z/2) / Γ(d/2 + z/2)` for `ℜ z > -2`. -/
theorem integral_qd_mul_cexp {d : ℕ} (hd : 3 ≤ d) {z : ℂ} (hz : -2 < z.re) :
    ∫ t in Ioi (0 : ℝ), (qd d t : ℂ) * cexp (-(z * t)) =
      Gamma ((d : ℂ) / 2) * Gamma (1 + z / 2) / Gamma ((d : ℂ) / 2 + z / 2) := by
  have hs := re_s hz
  have hr := re_rho hd
  have hB := Gamma_mul_Gamma_eq_betaIntegral hs hr
  have hsum : 1 + z / 2 + ((d : ℂ) - 2) / 2 = (d : ℂ) / 2 + z / 2 := by ring
  have hne : Gamma ((d : ℂ) / 2 + z / 2) ≠ 0 := by
    rw [← hsum]
    exact Gamma_ne_zero_of_re_pos (by rw [add_re]; exact add_pos hs hr)
  have hr0 : ((d : ℂ) - 2) / 2 ≠ 0 := fun h => by simp [h] at hr
  have hG : Gamma ((d : ℂ) / 2) = ((d : ℂ) - 2) / 2 * Gamma (((d : ℂ) - 2) / 2) := by
    rw [← Gamma_add_one _ hr0]
    congr 1
    ring
  rw [hsum] at hB
  rw [integral_qd_mul_cexp_eq_beta, eq_div_iff hne, hG]
  linear_combination (-(((d : ℂ) - 2) / 2)) * hB

/-- **(2.4)**, for every `d ≥ 3`. -/
theorem integral_qd_fourier {d : ℕ} (hd : 3 ≤ d) (ξ : ℝ) :
    ∫ t in Ioi (0 : ℝ), (qd d t : ℂ) * cexp (-((ξ : ℂ) * t * I)) =
      Gamma ((d : ℂ) / 2) * Gamma (1 + (ξ : ℂ) / 2 * I) / Gamma ((d : ℂ) / 2 + (ξ : ℂ) / 2 * I) := by
  have h := integral_qd_mul_cexp hd (z := (ξ : ℂ) * I) (by simp)
  rw [show (ξ : ℂ) / 2 * I = (ξ : ℂ) * I / 2 by ring, ← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  show (qd d t : ℂ) * cexp (-((ξ : ℂ) * t * I)) = (qd d t : ℂ) * cexp (-((ξ : ℂ) * I * t))
  rw [show (ξ : ℂ) * t * I = (ξ : ℂ) * I * t by ring]

end OddDimQuantumCones.Tf
