import MinkowskiContent.Killed.Defs
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Gaussian integrals of the heat kernel and the Chapman–Kolmogorov identity (blueprint C, node K2 (b))

Source: [MC] §6.1, §10; blueprint `blueprint/C.md` §C.K, node **K2 (b)**.

* `integral_heatDens_sub` : `∫ p_t(z - a) dz = 1`;
* `heatDens_mul_exp_eq`, `integral_heatDens_mul_exp` : `∫ p_t(z - y) e^{λz} dz = e^{λy + λ²t/2}`;
* `integral_heatDens_mul_heatDens` : `∫ p_s(u - y) p_r(z - u) du = p_{s+r}(z - y)` (Gaussian convolution, by completing
  the square);
* `integral_Ioi_add_comp_neg` : `∫_0^∞ (F(z) + F(-z)) dz = ∫ F` (the symmetrization used for odd/even integrands);
* `integral_killedDens_mul_killedDens` (**K2 (b)**, driftless): `∫_0^∞ p⁺_s(y,u) p⁺_r(u,z) du = p⁺_{s+r}(y,z)`;
* `integral_killedDriftDens_mul_killedDriftDens` (**K2 (b)**): `∫_0^∞ p^{μ,+}_s(y,u) p^{μ,+}_r(u,z) du = p^{μ,+}_{s+r}(y,z)`.

**[CHANGED: K2 (b) is proved analytically (four Gaussian convolutions after the reflection `u ↦ -u`), not by the simple
Markov property as in blueprint C; same statement, for all real `y, z`.]**
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Real MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace MinkowskiContent.Killed

/-! ### Basic Gaussian integrals -/

theorem integral_heatDens_sub {t : ℝ} (ht : 0 < t) (a : ℝ) : ∫ z, heatDens t (z - a) = 1 := by
  have h := integral_gaussianPDFReal_eq_one a (v := t.toNNReal) (by simpa using ht)
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  rw [gaussianPDFReal_eq_heatDens a ht.le]

theorem integrable_heatDens_sub {t : ℝ} (ht : 0 < t) (a : ℝ) : Integrable fun z => heatDens t (z - a) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_heatDens_sub ht a]
  exact one_ne_zero

/-- Completing the square: `p_t(z - y) e^{λz} = e^{λy + λ²t/2} p_t(z - y - λt)`. -/
theorem heatDens_mul_exp_eq {t : ℝ} (ht : 0 < t) (lam y z : ℝ) :
    heatDens t (z - y) * exp (lam * z) = exp (lam * y + lam ^ 2 * t / 2) * heatDens t (z - (y + lam * t)) := by
  unfold heatDens
  rw [mul_assoc, ← exp_add, mul_left_comm, ← exp_add]
  congr 2
  field_simp
  ring

theorem integrable_heatDens_mul_exp {t : ℝ} (ht : 0 < t) (lam y : ℝ) :
    Integrable fun z => heatDens t (z - y) * exp (lam * z) := by
  simp_rw [heatDens_mul_exp_eq ht]
  exact (integrable_heatDens_sub ht _).const_mul _

/-- The Gaussian moment generating function: `∫ p_t(z - y) e^{λz} dz = e^{λy + λ²t/2}`. -/
theorem integral_heatDens_mul_exp {t : ℝ} (ht : 0 < t) (lam y : ℝ) :
    ∫ z, heatDens t (z - y) * exp (lam * z) = exp (lam * y + lam ^ 2 * t / 2) := by
  simp_rw [heatDens_mul_exp_eq ht]
  rw [integral_const_mul, integral_heatDens_sub ht, mul_one]

/-- Completing the square in the convolution of two heat kernels. -/
theorem heatDens_mul_heatDens_eq {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (y z u : ℝ) :
    heatDens s (u - y) * heatDens r (z - u) =
      heatDens (s + r) (z - y) * (√((s + r) / (2 * s * r) / π) *
        exp (-((s + r) / (2 * s * r)) * (u - (r * y + s * z) / (s + r)) ^ 2)) := by
  unfold heatDens
  have hsr : 0 < s + r := add_pos hs hr
  have hc : (√(2 * π * s))⁻¹ * (√(2 * π * r))⁻¹ = (√(2 * π * (s + r)))⁻¹ * √((s + r) / (2 * s * r) / π) := by
    rw [← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.2 (by positivity)),
      ← Real.sqrt_mul (inv_nonneg.2 (by positivity))]
    congr 1
    field_simp
  have he : -(u - y) ^ 2 / (2 * s) + -(z - u) ^ 2 / (2 * r) =
      -(z - y) ^ 2 / (2 * (s + r)) + -((s + r) / (2 * s * r)) * (u - (r * y + s * z) / (s + r)) ^ 2 := by
    field_simp
    ring
  calc (√(2 * π * s))⁻¹ * exp (-(u - y) ^ 2 / (2 * s)) * ((√(2 * π * r))⁻¹ * exp (-(z - u) ^ 2 / (2 * r)))
      = ((√(2 * π * s))⁻¹ * (√(2 * π * r))⁻¹) * exp (-(u - y) ^ 2 / (2 * s) + -(z - u) ^ 2 / (2 * r)) := by
        rw [exp_add]; ring
    _ = _ := by rw [hc, he, exp_add]; ring

/-- **Gaussian convolution**: `∫ p_s(u - y) p_r(z - u) du = p_{s+r}(z - y)`. -/
theorem integral_heatDens_mul_heatDens {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (y z : ℝ) :
    ∫ u, heatDens s (u - y) * heatDens r (z - u) = heatDens (s + r) (z - y) := by
  have hc : 0 < (s + r) / (2 * s * r) := by positivity
  simp_rw [heatDens_mul_heatDens_eq hs hr y z]
  rw [integral_const_mul, integral_const_mul,
    integral_sub_right_eq_self (fun u => exp (-((s + r) / (2 * s * r)) * u ^ 2)), integral_gaussian,
    ← Real.sqrt_mul (by positivity), div_mul_div_comm, mul_comm π, div_self (by positivity), Real.sqrt_one,
    mul_one]

theorem integrable_heatDens_mul_heatDens {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (y z : ℝ) :
    Integrable fun u => heatDens s (u - y) * heatDens r (z - u) := by
  have hc : 0 < (s + r) / (2 * s * r) := by positivity
  simp_rw [heatDens_mul_heatDens_eq hs hr y z]
  refine ((((integrable_exp_neg_mul_sq hc).comp_sub_right ((r * y + s * z) / (s + r))).const_mul _).const_mul _)

/-! ### Symmetrization -/

/-- `∫_0^∞ (F(z) + F(-z)) dz = ∫_ℝ F`. -/
theorem integral_Ioi_add_comp_neg {F : ℝ → ℝ} (hF : Integrable F) :
    ∫ z in Ioi (0 : ℝ), (F z + F (-z)) = ∫ z, F z := by
  have hFn : Integrable fun z => F (-z) := hF.comp_neg
  rw [integral_add hF.integrableOn hFn.integrableOn, integral_comp_neg_Ioi, neg_zero, add_comm,
    intervalIntegral.integral_Iic_add_Ioi hF.integrableOn hF.integrableOn]

theorem integrableOn_Ioi_add_comp_neg {F : ℝ → ℝ} (hF : Integrable F) :
    IntegrableOn (fun z => F z + F (-z)) (Ioi 0) :=
  (hF.add hF.comp_neg).integrableOn

/-! ### Chapman–Kolmogorov -/

/-- The product of two killed kernels as a symmetrized difference of heat-kernel products. -/
theorem killedDens_mul_killedDens_eq (s r y z u : ℝ) :
    killedDens s y u * killedDens r u z =
      (heatDens s (u - y) * heatDens r (z - u) - heatDens s (u - -y) * heatDens r (z - u)) +
        (heatDens s (-u - y) * heatDens r (z - -u) - heatDens s (-u - -y) * heatDens r (z - -u)) := by
  have e1 : heatDens s (-u - y) = heatDens s (u + y) := by rw [← heatDens_neg]; ring_nf
  have e2 : heatDens s (-u - -y) = heatDens s (u - y) := by rw [← heatDens_neg]; ring_nf
  rw [e1, e2, killedDens, killedDens, sub_neg_eq_add, sub_neg_eq_add]
  ring

/-- **K2 (b), driftless** (Chapman–Kolmogorov for the killed kernel): `∫_0^∞ p⁺_s(y,u) p⁺_r(u,z) du = p⁺_{s+r}(y,z)`
for `s, r > 0` and all real `y, z`. -/
theorem integral_killedDens_mul_killedDens {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (y z : ℝ) :
    ∫ u in Ioi (0 : ℝ), killedDens s y u * killedDens r u z = killedDens (s + r) y z := by
  set F : ℝ → ℝ := fun u => heatDens s (u - y) * heatDens r (z - u) - heatDens s (u - -y) * heatDens r (z - u)
  have hF : Integrable F :=
    (integrable_heatDens_mul_heatDens hs hr y z).sub (integrable_heatDens_mul_heatDens hs hr (-y) z)
  have e : (fun u => killedDens s y u * killedDens r u z) = fun u => F u + F (-u) := by
    funext u
    rw [killedDens_mul_killedDens_eq]
  rw [e, integral_Ioi_add_comp_neg hF, integral_sub (integrable_heatDens_mul_heatDens hs hr y z)
    (integrable_heatDens_mul_heatDens hs hr (-y) z), integral_heatDens_mul_heatDens hs hr,
    integral_heatDens_mul_heatDens hs hr, killedDens, sub_neg_eq_add]

theorem integrableOn_killedDens_mul_killedDens {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (y z : ℝ) :
    IntegrableOn (fun u => killedDens s y u * killedDens r u z) (Ioi 0) := by
  set F : ℝ → ℝ := fun u => heatDens s (u - y) * heatDens r (z - u) - heatDens s (u - -y) * heatDens r (z - u)
  have hF : Integrable F :=
    (integrable_heatDens_mul_heatDens hs hr y z).sub (integrable_heatDens_mul_heatDens hs hr (-y) z)
  have e : (fun u => killedDens s y u * killedDens r u z) = fun u => F u + F (-u) := by
    funext u
    rw [killedDens_mul_killedDens_eq]
  rw [e]
  exact integrableOn_Ioi_add_comp_neg hF

/-- **K2 (b)** (blueprint C): `∫_0^∞ p^{μ,+}_s(y,u) p^{μ,+}_r(u,z) du = p^{μ,+}_{s+r}(y,z)` for `s, r > 0`, every drift
`μ` and all real `y, z`. -/
theorem integral_killedDriftDens_mul_killedDriftDens (μ : ℝ) {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (y z : ℝ) :
    ∫ u in Ioi (0 : ℝ), killedDriftDens μ s y u * killedDriftDens μ r u z = killedDriftDens μ (s + r) y z := by
  have e : (fun u => killedDriftDens μ s y u * killedDriftDens μ r u z) =
      fun u => exp (μ * (z - y) - μ ^ 2 * (s + r) / 2) * (killedDens s y u * killedDens r u z) := by
    funext u
    simp only [killedDriftDens]
    rw [show exp (μ * (z - y) - μ ^ 2 * (s + r) / 2) =
      exp (μ * (u - y) - μ ^ 2 * s / 2) * exp (μ * (z - u) - μ ^ 2 * r / 2) by rw [← exp_add]; ring_nf]
    ring
  rw [e, integral_const_mul, integral_killedDens_mul_killedDens hs hr, killedDriftDens]

end MinkowskiContent.Killed
