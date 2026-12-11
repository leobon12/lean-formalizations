import MinkowskiContent.Killed.Laplace
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.RCLike.Sqrt

/-!
# The complex Laplace transform of the heat kernel (blueprint C, node K4)

Source: [MC] §11 (proof of Lemma 11.1 (b)); blueprint `blueprint/C.md` §C.K, node **K4**.

For `s ∈ ℂ` with `Re s > 0` and `a ∈ ℂ` with `a² = 2s`, `Re a > 0` (so `a = √(2s)`, principal branch):

* `integral_cexp_mul_heatDens`: `∫_0^∞ e^{-st} p_t(v) dt = e^{-a|v|}/a` for every real `v`;
* `integral_cexp_mul_killedDens`: `∫_0^∞ e^{-st} p⁺_t(y,z) dt = R_a(y,z)` (`z + y ≥ 0`), where
  `resolventRC a y z = R_a(y,z) = (e^{-a|z-y|} - e^{-a(z+y)})/a`;
* `integral_cexp_mul_heatDens_sqrt`, `integral_cexp_mul_killedDens_sqrt`: the same with `a = Complex.sqrt (2s)`
  (Mathlib's principal square root `w ^ (1/2)`);
* `resolventRC_eq_integral`: `R_a(y,z) = ∫_{z-y}^{z+y} e^{-au} du` (`y ≤ z`), and the bound `norm_resolventRC_le`:
  `|R_a(y,z)| ≤ R_δ(y,z) e^{-(Re a - δ)(z-y)}` for `0 < δ ≤ Re a`, `0 ≤ y ≤ z` (blueprint C, proof of Lemma 11.1 (b)).

Proof of K4 (blueprint C): (i) `p_t(v) = ∫ e^{-2π²tξ²} e^{2πivξ} dξ` (Mathlib's `integral_cexp_quadratic`);
(ii) Fubini on `(0,∞) × ℝ` (the modulus integrates to `∫_0^∞ e^{-(Re s)t} (2πt)^{-1/2} dt < ∞`);
(iii) `∫_0^∞ e^{-(s+2π²ξ²)t} dt = 1/(s+2π²ξ²)` (`integral_exp_mul_complex_Ioi`);
(iv) the Fourier transform of `g(x) = e^{-a|x|}` is `ĝ(ξ) = 2a/(a² + 4π²ξ²)` (two half lines), which is integrable,
and Fourier inversion (`Continuous.fourierInv_fourier_eq`) gives `∫ e^{2πivξ} ĝ(ξ) dξ = e^{-a|v|}`; since `a² = 2s`,
`1/(s+2π²ξ²) = ĝ(ξ)/a`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Real MeasureTheory Set
open scoped FourierTransform

namespace MinkowskiContent.Killed

/-! ### The heat kernel as a Gaussian Fourier integral -/

/-- `p_t(v) = ∫ e^{-2π²tξ²} e^{2πivξ} dξ` for `t > 0` (blueprint C, K4 (i)). -/
theorem heatDens_eq_integral_cexp {t : ℝ} (ht : 0 < t) (v : ℝ) :
    (heatDens t v : ℂ) =
      ∫ ξ : ℝ, Complex.exp (-(2 * π ^ 2 * t : ℂ) * ξ ^ 2 + 2 * π * Complex.I * v * ξ) := by
  have hpos : 0 < 2 * π ^ 2 * t := by positivity
  have hb : (-(2 * π ^ 2 * t : ℂ)).re < 0 := by
    have : (-(2 * π ^ 2 * t : ℂ)).re = -(2 * π ^ 2 * t) := by
      rw [show (2 * π ^ 2 * t : ℂ) = ((2 * π ^ 2 * t : ℝ) : ℂ) by push_cast; ring]
      rw [Complex.neg_re, Complex.ofReal_re]
    rw [this]
    linarith
  have h := integral_cexp_quadratic hb (2 * π * Complex.I * v) 0
  simp only [add_zero] at h
  rw [h]
  have e1 : (π : ℂ) / -(-(2 * π ^ 2 * t : ℂ)) = ((2 * π * t)⁻¹ : ℝ) := by
    push_cast
    field_simp
  have e2 : (0 : ℂ) - (2 * π * Complex.I * v) ^ 2 / (4 * -(2 * π ^ 2 * t : ℂ)) =
      ((-v ^ 2 / (2 * t) : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring_nf
    simp [Complex.I_sq]
  rw [e1, e2, ← Complex.ofReal_exp]
  rw [show ((1 / 2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow (by positivity)]
  rw [heatDens, ← Complex.ofReal_mul]
  congr 1
  rw [← Real.sqrt_eq_rpow, Real.sqrt_inv]

/-! ### The Fourier transform of `e^{-a|x|}` and its inversion -/

theorem continuous_cexp_neg_mul_abs (a : ℂ) : Continuous (fun x : ℝ => Complex.exp (-(a * |x|))) := by
  fun_prop

theorem integrable_cexp_neg_mul_abs {a : ℂ} (ha : 0 < a.re) :
    Integrable (fun x : ℝ => Complex.exp (-(a * |x|))) := by
  have i₁ : IntegrableOn (fun x : ℝ => Complex.exp (-(a * |x|))) (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi (a := -a) (by simpa using ha) 0).congr_fun (fun x hx => by
      simp only [abs_of_pos (show (0 : ℝ) < x from hx)]; ring_nf) measurableSet_Ioi
  have i₂ : IntegrableOn (fun x : ℝ => Complex.exp (-(a * |x|))) (Iic 0) :=
    (integrableOn_exp_mul_complex_Iic (a := a) ha 0).congr_fun (fun x hx => by
      simp only [abs_of_nonpos (show x ≤ (0 : ℝ) from hx)]; push_cast; ring_nf) measurableSet_Iic
  have := i₂.union i₁
  rwa [Iic_union_Ioi, integrableOn_univ] at this

/-- The Fourier transform of `g(x) = e^{-a|x|}` (`Re a > 0`): `ĝ(ξ) = ∫ e^{-a|x|} e^{-2πixξ} dx = 2a/(a² + 4π²ξ²)`
(blueprint C, K4 (iv)). -/
theorem fourier_cexp_neg_mul_abs {a : ℂ} (ha : 0 < a.re) (ξ : ℝ) :
    𝓕 (fun x : ℝ => Complex.exp (-(a * |x|))) ξ = 2 * a / (a ^ 2 + 4 * π ^ 2 * ξ ^ 2) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  set b₁ : ℂ := -a - 2 * π * ξ * Complex.I with hb₁
  set b₂ : ℂ := a - 2 * π * ξ * Complex.I with hb₂
  have hb₁re : b₁.re < 0 := by simp [hb₁]; linarith
  have hb₂re : 0 < b₂.re := by simp [hb₂]; linarith
  have hb₁ne : b₁ ≠ 0 := fun h => by simp [h] at hb₁re
  have hb₂ne : b₂ ≠ 0 := fun h => by simp [h] at hb₂re
  have e₁ : ∀ x ∈ Ioi (0 : ℝ), Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * Complex.exp (-(a * |x|)) =
      Complex.exp (b₁ * x) := by
    intro x hx
    rw [abs_of_pos hx, ← Complex.exp_add, hb₁]
    congr 1
    push_cast
    ring
  have e₂ : ∀ x ∈ Iic (0 : ℝ), Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * Complex.exp (-(a * |x|)) =
      Complex.exp (b₂ * x) := by
    intro x hx
    rw [abs_of_nonpos hx, ← Complex.exp_add, hb₂]
    congr 1
    push_cast
    ring
  have i₁ : IntegrableOn (fun x : ℝ => Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * Complex.exp (-(a * |x|)))
      (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi hb₁re 0).congr_fun (fun x hx => (e₁ x hx).symm) measurableSet_Ioi
  have i₂ : IntegrableOn (fun x : ℝ => Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * Complex.exp (-(a * |x|)))
      (Iic 0) :=
    (integrableOn_exp_mul_complex_Iic hb₂re 0).congr_fun (fun x hx => (e₂ x hx).symm) measurableSet_Iic
  rw [← intervalIntegral.integral_Iic_add_Ioi i₂ i₁, setIntegral_congr_fun measurableSet_Ioi e₁,
    setIntegral_congr_fun measurableSet_Iic e₂, integral_exp_mul_complex_Ioi hb₁re,
    integral_exp_mul_complex_Iic hb₂re]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hden : a ^ 2 + 4 * π ^ 2 * ξ ^ 2 = -(b₁ * b₂) := by
    rw [hb₁, hb₂]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hden]
  field_simp
  rw [hb₁, hb₂]
  ring

/-- `|2a/(a² + 4π²ξ²)| ≤ (2|a|/m) (1 + ξ²)⁻¹` with `m = min(Re a², 4π²)`. -/
theorem norm_two_mul_div_le {a : ℂ} (ha2 : 0 < (a ^ 2).re) (ξ : ℝ) :
    ‖2 * a / (a ^ 2 + 4 * π ^ 2 * ξ ^ 2)‖ ≤
      2 * ‖a‖ / min (a ^ 2).re (4 * π ^ 2) * (1 + ξ ^ 2)⁻¹ := by
  set m := min (a ^ 2).re (4 * π ^ 2) with hm_def
  have hm : 0 < m := lt_min ha2 (by positivity)
  have hre : (a ^ 2 + 4 * π ^ 2 * ξ ^ 2 : ℂ).re = (a ^ 2).re + 4 * π ^ 2 * ξ ^ 2 := by
    rw [Complex.add_re]
    congr 1
    rw [show (4 * π ^ 2 * ξ ^ 2 : ℂ) = ((4 * π ^ 2 * ξ ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  have hlow : m * (1 + ξ ^ 2) ≤ ‖a ^ 2 + 4 * π ^ 2 * ξ ^ 2‖ := by
    calc m * (1 + ξ ^ 2) = m + m * ξ ^ 2 := by ring
      _ ≤ (a ^ 2).re + 4 * π ^ 2 * ξ ^ 2 := by
        gcongr
        · exact min_le_left _ _
        · exact min_le_right _ _
      _ = (a ^ 2 + 4 * π ^ 2 * ξ ^ 2 : ℂ).re := hre.symm
      _ ≤ ‖a ^ 2 + 4 * π ^ 2 * ξ ^ 2‖ := Complex.re_le_norm _
  have hpos : 0 < m * (1 + ξ ^ 2) := by positivity
  rw [norm_div, norm_mul, Complex.norm_two, ← div_eq_mul_inv, div_div]
  exact div_le_div_of_nonneg_left (by positivity) hpos hlow

theorem add_ne_zero_of_re_pos {a : ℂ} (ha2 : 0 < (a ^ 2).re) (ξ : ℝ) : a ^ 2 + 4 * π ^ 2 * ξ ^ 2 ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  rw [Complex.add_re, show (4 * π ^ 2 * ξ ^ 2 : ℂ) = ((4 * π ^ 2 * ξ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re, Complex.zero_re] at this
  nlinarith [sq_nonneg ξ, pi_pos]

theorem integrable_two_mul_div {a : ℂ} (ha2 : 0 < (a ^ 2).re) :
    Integrable (fun ξ : ℝ => 2 * a / (a ^ 2 + 4 * π ^ 2 * ξ ^ 2)) := by
  refine (integrable_inv_one_add_sq.const_mul (2 * ‖a‖ / min (a ^ 2).re (4 * π ^ 2))).mono' ?_ ?_
  · exact (continuous_const.div (by fun_prop) (add_ne_zero_of_re_pos ha2)).aestronglyMeasurable
  · exact ae_of_all _ (norm_two_mul_div_le ha2)

/-- **Fourier inversion for `e^{-a|x|}`** (blueprint C, K4 (iv)): `∫ e^{2πivξ} 2a/(a² + 4π²ξ²) dξ = e^{-a|v|}` for
`Re a > 0` and `Re a² > 0`. -/
theorem integral_cexp_mul_two_mul_div {a : ℂ} (ha : 0 < a.re) (ha2 : 0 < (a ^ 2).re) (v : ℝ) :
    ∫ ξ : ℝ, Complex.exp (2 * π * Complex.I * v * ξ) * (2 * a / (a ^ 2 + 4 * π ^ 2 * ξ ^ 2)) =
      Complex.exp (-(a * |v|)) := by
  have hF : 𝓕 (fun x : ℝ => Complex.exp (-(a * |x|))) =
      fun ξ : ℝ => 2 * a / (a ^ 2 + 4 * π ^ 2 * ξ ^ 2) :=
    funext fun ξ => fourier_cexp_neg_mul_abs ha ξ
  have hint : Integrable (𝓕 (fun x : ℝ => Complex.exp (-(a * |x|)))) := by
    rw [hF]; exact integrable_two_mul_div ha2
  have h := congrFun ((continuous_cexp_neg_mul_abs a).fourierInv_fourier_eq
    (integrable_cexp_neg_mul_abs ha) hint) v
  rw [Real.fourierInv_eq', hF] at h
  simp only [smul_eq_mul] at h
  rw [← h]
  congr 1
  funext ξ
  congr 2
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  ring

/-! ### K4 -/

theorem norm_cexp_mul_heatDens (s : ℂ) (t v : ℝ) :
    ‖Complex.exp (-(s * t)) * heatDens t v‖ = exp (-(s.re * t)) * heatDens t v := by
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (heatDens_nonneg t v)]
  simp [Complex.mul_re]

theorem integrableOn_cexp_mul_heatDens {s : ℂ} (hs : 0 < s.re) (v : ℝ) :
    IntegrableOn (fun t : ℝ => Complex.exp (-(s * t)) * heatDens t v) (Ioi 0) := by
  set δ := √(2 * s.re) with hδ_def
  have hδ : 0 < δ := Real.sqrt_pos.2 (by linarith)
  have hδ2 : δ ^ 2 = 2 * s.re := Real.sq_sqrt (by linarith)
  refine Integrable.mono' (integrableOn_exp_mul_heatDens hδ v) ?_ (ae_of_all _ fun t => ?_)
  · exact ((by fun_prop : Continuous fun t : ℝ => Complex.exp (-(s * t))).aestronglyMeasurable).mul
      ((Complex.measurable_ofReal.comp (measurable_heatDens_uncurry.comp
        (measurable_id.prodMk measurable_const))).aestronglyMeasurable)
  · rw [norm_cexp_mul_heatDens, hδ2]
    refine le_of_eq ?_
    congr 2
    ring

/-- **K4** (blueprint C): for `Re s > 0` and `a` with `a² = 2s`, `Re a > 0` (i.e. `a = √(2s)`, principal branch):
`∫_0^∞ e^{-st} p_t(v) dt = e^{-a|v|}/a` for every real `v`. -/
theorem integral_cexp_mul_heatDens {s a : ℂ} (hs : 0 < s.re) (ha2 : a ^ 2 = 2 * s) (ha : 0 < a.re) (v : ℝ) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-(s * t)) * heatDens t v = Complex.exp (-(a * |v|)) / a := by
  set f : ℝ → ℝ → ℂ := fun t ξ => Complex.exp (-(s * t)) *
    Complex.exp (-(2 * π ^ 2 * t : ℂ) * ξ ^ 2 + 2 * π * Complex.I * v * ξ) with hf
  -- (i): the Gaussian Fourier representation of `p_t(v)`
  have h1 : ∫ t in Ioi (0 : ℝ), Complex.exp (-(s * t)) * heatDens t v =
      ∫ t in Ioi (0 : ℝ), ∫ ξ : ℝ, f t ξ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [hf]
    rw [integral_const_mul, ← heatDens_eq_integral_cexp ht v]
  -- (ii): Fubini
  have hcont : Continuous (Function.uncurry f) := by
    simp only [hf]
    fun_prop
  have hnorm : ∀ t ξ : ℝ, ‖f t ξ‖ = exp (-(s.re * t)) * exp (-(2 * π ^ 2 * t) * ξ ^ 2) := by
    intro t ξ
    simp only [hf]
    have e : (-(2 * π ^ 2 * t : ℂ) * ξ ^ 2 + 2 * π * Complex.I * v * ξ) =
        ((-(2 * π ^ 2 * t) * ξ ^ 2 : ℝ) : ℂ) + ((2 * π * v * ξ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [e, Complex.exp_add, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_exp,
      Complex.norm_exp, Complex.ofReal_re]
    congr 2
    simp [Complex.mul_re]
  have hint : Integrable (Function.uncurry f) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [integrable_prod_iff hcont.aestronglyMeasurable]
    constructor
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
      have hb : 0 < (2 * π ^ 2 * t : ℂ).re := by
        rw [show (2 * π ^ 2 * t : ℂ) = ((2 * π ^ 2 * t : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
        have : (0 : ℝ) < t := ht
        positivity
      have := (integrable_cexp_quadratic hb (2 * π * Complex.I * v) 0).const_mul (Complex.exp (-(s * t)))
      simp only [add_zero] at this
      exact this
    · set δ := √(2 * s.re) with hδ_def
      have hδ : 0 < δ := Real.sqrt_pos.2 (by linarith)
      have hδ2 : δ ^ 2 = 2 * s.re := Real.sq_sqrt (by linarith)
      refine (integrableOn_exp_mul_heatDens hδ 0).congr_fun (fun t ht => ?_) measurableSet_Ioi
      have ht' : (0 : ℝ) < t := ht
      change _ = ∫ ξ : ℝ, ‖f t ξ‖
      simp_rw [hnorm]
      rw [integral_const_mul, integral_gaussian, heatDens, hδ2]
      have e1 : π / (2 * π ^ 2 * t) = (2 * π * t)⁻¹ := by field_simp
      rw [e1, Real.sqrt_inv]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div, exp_zero,
        mul_one]
      congr 2
      ring
  rw [h1, integral_integral_swap hint]
  -- (iii): the time integral
  have hre : ∀ ξ : ℝ, 0 < (s + 2 * π ^ 2 * ξ ^ 2).re := by
    intro ξ
    rw [Complex.add_re, show (2 * π ^ 2 * ξ ^ 2 : ℂ) = ((2 * π ^ 2 * ξ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
    positivity
  have hne : ∀ ξ : ℝ, s + 2 * π ^ 2 * ξ ^ 2 ≠ 0 := fun ξ h => by
    have := hre ξ
    rw [h, Complex.zero_re] at this
    exact lt_irrefl _ this
  have h3 : ∀ ξ : ℝ, ∫ t in Ioi (0 : ℝ), f t ξ =
      Complex.exp (2 * π * Complex.I * v * ξ) / (s + 2 * π ^ 2 * ξ ^ 2) := by
    intro ξ
    have hre' : (-(s + 2 * π ^ 2 * ξ ^ 2)).re < 0 := by
      rw [Complex.neg_re]; linarith [hre ξ]
    have e : ∀ t : ℝ, f t ξ = Complex.exp (2 * π * Complex.I * v * ξ) *
        Complex.exp (-(s + 2 * π ^ 2 * ξ ^ 2) * t) := by
      intro t
      simp only [hf]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
    simp_rw [e]
    rw [integral_const_mul, integral_exp_mul_complex_Ioi hre' 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [div_neg, neg_div, neg_neg, mul_one_div]
  simp_rw [h3]
  -- (iv): Fourier inversion, with `a² = 2s`
  have ha0 : a ≠ 0 := fun h => by rw [h, Complex.zero_re] at ha; exact lt_irrefl _ ha
  have ha2re : 0 < (a ^ 2).re := by
    rw [ha2, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
    linarith
  have h4 : ∀ ξ : ℝ, Complex.exp (2 * π * Complex.I * v * ξ) / (s + 2 * π ^ 2 * ξ ^ 2) =
      a⁻¹ * (Complex.exp (2 * π * Complex.I * v * ξ) * (2 * a / (a ^ 2 + 4 * π ^ 2 * ξ ^ 2))) := by
    intro ξ
    have := hne ξ
    rw [ha2, show 2 * s + 4 * (π : ℂ) ^ 2 * (ξ : ℂ) ^ 2 = 2 * (s + 2 * π ^ 2 * ξ ^ 2) by ring]
    field_simp
  simp_rw [h4]
  rw [integral_const_mul, integral_cexp_mul_two_mul_div ha ha2re v, div_eq_inv_mul]

/-! ### The complex resolvent kernel `R_a` and the killed form of K4 -/

/-- The complex resolvent kernel `R_a(y,z) = (e^{-a|z-y|} - e^{-a(z+y)})/a` (blueprint C §C.0). For real `a = δ` it is
`resolventR δ y z` (`resolventRC_ofReal`). -/
def resolventRC (a : ℂ) (y z : ℝ) : ℂ := (Complex.exp (-(a * |z - y|)) - Complex.exp (-(a * (z + y)))) / a

theorem resolventRC_ofReal (δ y z : ℝ) : resolventRC δ y z = resolventR δ y z := by
  rw [resolventRC, resolventR]
  push_cast
  rfl

theorem integrableOn_cexp_mul_killedDens {s : ℂ} (hs : 0 < s.re) (y z : ℝ) :
    IntegrableOn (fun t : ℝ => Complex.exp (-(s * t)) * killedDens t y z) (Ioi 0) := by
  have e : (fun t : ℝ => Complex.exp (-(s * t)) * killedDens t y z) = fun t : ℝ =>
      Complex.exp (-(s * t)) * heatDens t (z - y) - Complex.exp (-(s * t)) * heatDens t (z + y) := by
    funext t
    rw [killedDens, Complex.ofReal_sub, mul_sub]
  rw [e]
  exact (integrableOn_cexp_mul_heatDens hs _).sub (integrableOn_cexp_mul_heatDens hs _)

/-- **K4, killed form** (blueprint C): `∫_0^∞ e^{-st} p⁺_t(y,z) dt = R_a(y,z)` for `Re s > 0`, `a² = 2s`, `Re a > 0` and
`z + y ≥ 0`. -/
theorem integral_cexp_mul_killedDens {s a : ℂ} (hs : 0 < s.re) (ha2 : a ^ 2 = 2 * s) (ha : 0 < a.re) {y z : ℝ}
    (hyz : 0 ≤ z + y) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-(s * t)) * killedDens t y z = resolventRC a y z := by
  have e : (fun t : ℝ => Complex.exp (-(s * t)) * killedDens t y z) = fun t : ℝ =>
      Complex.exp (-(s * t)) * heatDens t (z - y) - Complex.exp (-(s * t)) * heatDens t (z + y) := by
    funext t
    rw [killedDens, Complex.ofReal_sub, mul_sub]
  rw [e, integral_sub (integrableOn_cexp_mul_heatDens hs _) (integrableOn_cexp_mul_heatDens hs _),
    integral_cexp_mul_heatDens hs ha2 ha, integral_cexp_mul_heatDens hs ha2 ha, abs_of_nonneg hyz, resolventRC,
    sub_div, Complex.ofReal_add]

/-! ### The principal square root -/

/-- Mathlib's principal square root (`Complex.sqrt w = w ^ (1/2)`) squares back to `w`. -/
theorem sqrt_sq_eq (w : ℂ) : Complex.sqrt w ^ 2 = w := by
  have := Complex.cpow_nat_inv_pow w (n := 2) two_ne_zero
  simp only [Nat.cast_ofNat] at this
  exact this

/-- `Re √w = √((|w| + Re w)/2)`. -/
theorem re_sqrt_eq (w : ℂ) : (Complex.sqrt w).re = √((‖w‖ + w.re) / 2) :=
  Complex.cpow_inv_two_re w

theorem re_sqrt_pos {w : ℂ} (hw : 0 < w.re) : 0 < (Complex.sqrt w).re := by
  rw [re_sqrt_eq]
  refine Real.sqrt_pos.2 ?_
  have := Complex.abs_re_le_norm w
  have := le_abs_self w.re
  linarith

theorem re_two_mul_pos {s : ℂ} (hs : 0 < s.re) : 0 < (2 * s).re := by
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  linarith

/-- **K4** with the principal square root `a = √(2s)` (blueprint C, K4 as stated). -/
theorem integral_cexp_mul_heatDens_sqrt {s : ℂ} (hs : 0 < s.re) (v : ℝ) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-(s * t)) * heatDens t v =
      Complex.exp (-(Complex.sqrt (2 * s) * |v|)) / Complex.sqrt (2 * s) :=
  integral_cexp_mul_heatDens hs (sqrt_sq_eq _) (re_sqrt_pos (re_two_mul_pos hs)) v

/-- **K4, killed form**, with the principal square root `a = √(2s)`. -/
theorem integral_cexp_mul_killedDens_sqrt {s : ℂ} (hs : 0 < s.re) {y z : ℝ} (hyz : 0 ≤ z + y) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-(s * t)) * killedDens t y z = resolventRC (Complex.sqrt (2 * s)) y z :=
  integral_cexp_mul_killedDens hs (sqrt_sq_eq _) (re_sqrt_pos (re_two_mul_pos hs)) hyz

/-! ### `R_a` as an integral and its modulus -/

/-- For `y ≤ z`: `R_a(y,z) = ∫_{z-y}^{z+y} e^{-au} du` (`a ≠ 0`). -/
theorem resolventRC_eq_integral {a : ℂ} (ha : a ≠ 0) {y z : ℝ} (hyz : y ≤ z) :
    resolventRC a y z = ∫ u in (z - y)..(z + y), Complex.exp (-a * u) := by
  rw [integral_exp_mul_complex (neg_ne_zero.2 ha), resolventRC, abs_of_nonneg (sub_nonneg.2 hyz), div_neg,
    ← neg_div, neg_sub]
  push_cast
  ring_nf

/-- For `0 < δ`: `R_δ(y,z) = ∫_{z-y}^{z+y} e^{-δu} du` (`y ≤ z`). -/
theorem resolventR_eq_integral {δ : ℝ} (hδ : 0 < δ) {y z : ℝ} (hyz : y ≤ z) :
    resolventR δ y z = ∫ u in (z - y)..(z + y), exp (-(δ * u)) := by
  have h := resolventRC_eq_integral (a := (δ : ℂ)) (Complex.ofReal_ne_zero.2 hδ.ne') hyz
  rw [resolventRC_ofReal] at h
  have e : (fun u : ℝ => Complex.exp (-(δ : ℂ) * u)) = fun u : ℝ => ((exp (-(δ * u)) : ℝ) : ℂ) := by
    funext u
    push_cast
    ring_nf
  rw [e, intervalIntegral.integral_ofReal] at h
  exact_mod_cast h

/-- **The modulus of `R_a`** (blueprint C, proof of Lemma 11.1 (b)): for `0 < δ ≤ Re a` and `0 ≤ y ≤ z`,
`|R_a(y,z)| ≤ R_δ(y,z) e^{-(Re a - δ)(z-y)}` (since `|e^{-au}| = e^{-(Re a)u} ≤ e^{-δu} e^{-(Re a - δ)(z-y)}` for
`u ≥ z - y`). -/
theorem norm_resolventRC_le {a : ℂ} {δ : ℝ} (hδ : 0 < δ) (hδa : δ ≤ a.re) {y z : ℝ} (hy : 0 ≤ y)
    (hyz : y ≤ z) :
    ‖resolventRC a y z‖ ≤ resolventR δ y z * exp (-((a.re - δ) * (z - y))) := by
  have ha : a ≠ 0 := fun h => by rw [h, Complex.zero_re] at hδa; linarith
  have hle : z - y ≤ z + y := by linarith
  rw [resolventRC_eq_integral ha hyz, resolventR_eq_integral hδ hyz]
  calc ‖∫ u in (z - y)..(z + y), Complex.exp (-a * u)‖
      ≤ ∫ u in (z - y)..(z + y), ‖Complex.exp (-a * u)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hle
    _ ≤ ∫ u in (z - y)..(z + y), exp (-((a.re - δ) * (z - y))) * exp (-(δ * u)) := by
        refine intervalIntegral.integral_mono_on hle ?_ ?_ fun u hu => ?_
        · exact (by fun_prop : Continuous fun u : ℝ => ‖Complex.exp (-a * u)‖).intervalIntegrable _ _
        · exact (by fun_prop : Continuous fun u : ℝ =>
            exp (-((a.re - δ) * (z - y))) * exp (-(δ * u))).intervalIntegrable _ _
        · rw [Complex.norm_exp, ← exp_add]
          refine exp_le_exp.2 ?_
          have hre : (-a * (u : ℂ)).re = -(a.re * u) := by simp [Complex.mul_re]
          rw [hre]
          nlinarith [hu.1, hu.2]
    _ = (∫ u in (z - y)..(z + y), exp (-(δ * u))) * exp (-((a.re - δ) * (z - y))) := by
        rw [intervalIntegral.integral_const_mul, mul_comm]

end MinkowskiContent.Killed
