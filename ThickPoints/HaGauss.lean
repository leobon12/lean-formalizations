import ThickPoints.HaDefs
import Mathlib

/-!
# Step H3: exponential moments of the square of the norm of a Gaussian vector

* `integral_exp_sq_std`: `∫ e^{s|x|²} = (1-2s)^{-m/2}` for the standard Gaussian measure of `ℝ^m` and every real `s < 1/2`.
* `map_eq_of_varEq`: a centered Gaussian vector with `Var⟪t,G⟫ = σ²|t|²` has the law of `σ N`; `varEq_of_iIndepFun`: independent `N(0,σ²)` coordinates give such a vector.
* `exp_sq_of_varEq`: the exact formula for `VarEq`, for both signs of the exponent. `exp_sq_le`, `pow_norm_le`: parts (a) and (c) with Bochner integrals and the integrability. `main_H3`: the step.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace ThickPoints.Ha

universe u

/-! ### The standard Gaussian measure -/

theorem exp_sq_real {s : ℝ} (hs : 2 * s < 1) :
    Integrable (fun x : ℝ => Real.exp (s * x ^ 2)) (gaussianReal 0 1) ∧ ∫ x, Real.exp (s * x ^ 2) ∂(gaussianReal 0 1) = (√(1 - 2 * s))⁻¹ := by
  have hb : 0 < 1 / 2 - s := by linarith
  have h : ∀ x : ℝ, gaussianPDFReal 0 1 x * Real.exp (s * x ^ 2) = (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - s) * x ^ 2) := by
    intro x
    rw [gaussianPDFReal_def, mul_assoc, ← Real.exp_add]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    congr 2; ring
  constructor
  · rw [gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff (measurable_gaussianPDF _ _) (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)]
    simp only [toReal_gaussianPDF, mul_comm (Real.exp _), h]
    exact (integrable_exp_neg_mul_sq hb).const_mul _
  · rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul, h]
    rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    congr 1
    have : 1 - 2 * s ≠ 0 := by linarith
    have : (1 : ℝ) / 2 - s ≠ 0 := hb.ne'
    field_simp

theorem inv_sqrt_pow {a : ℝ} (ha : 0 < a) (m : ℕ) : (√a)⁻¹ ^ m = a ^ (-(m : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ha.le, ← Real.rpow_natCast, ← Real.rpow_mul ha.le]
  congr 1; ring

theorem exp_sq_std (m : ℕ) {s : ℝ} (hs : 2 * s < 1) :
    Integrable (fun x : EuclideanSpace ℝ (Fin m) => Real.exp (s * ‖x‖ ^ 2)) (stdGaussian _) ∧
      ∫ x : EuclideanSpace ℝ (Fin m), Real.exp (s * ‖x‖ ^ 2) ∂(stdGaussian _) = (1 - 2 * s) ^ (-(m : ℝ) / 2) := by
  have h : ∀ x : Fin m → ℝ, Real.exp (s * ‖WithLp.toLp 2 x‖ ^ 2) = ∏ i, Real.exp (s * x i ^ 2) := by
    intro x
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Real.exp_sum]
  have hm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin m) => Real.exp (s * ‖x‖ ^ 2)) ((Measure.pi (fun _ : Fin m ↦ gaussianReal 0 1)).map (WithLp.toLp 2)) :=
    Continuous.aestronglyMeasurable (by fun_prop)
  have hl : AEMeasurable (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) (Measure.pi (fun _ : Fin m ↦ gaussianReal 0 1)) := by fun_prop
  rw [← map_pi_eq_stdGaussian]
  constructor
  · rw [integrable_map_measure hm hl]
    simp only [Function.comp_def, h]
    exact Integrable.fintype_prod (f := fun _ x => Real.exp (s * x ^ 2)) fun _ => (exp_sq_real hs).1
  · rw [integral_map hl hm]
    simp only [h]
    rw [integral_fintype_prod_eq_pow (fun x : ℝ => Real.exp (s * x ^ 2)), (exp_sq_real hs).2, Fintype.card_fin, inv_sqrt_pow (by linarith)]

/-! ### Laws -/

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ} {G : Ω → EuclideanSpace ℝ (Fin m)} {σ : ℝ}

theorem integral_inner_zero (hG : HasGaussianLaw G P) (h0 : ∫ ω, G ω ∂P = 0) (t : EuclideanSpace ℝ (Fin m)) : ∫ ω, ⟪t, G ω⟫ ∂P = 0 := by
  rw [integral_inner hG.integrable, h0, inner_zero_right]

/-- The law of a centered Gaussian vector with `Var⟪t,G⟫ = σ²|t|²`. -/
theorem map_eq_of_varEq (hG : HasGaussianLaw G P) (h0 : ∫ ω, G ω ∂P = 0) (hv : VarEq G P σ) :
    P.map G = (stdGaussian (EuclideanSpace ℝ (Fin m))).map (fun x => σ • x) := by
  have := hG.isProbabilityMeasure
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [hG.charFun_map_eq, integral_inner_zero hG h0, hv t, charFun_map_smul, charFun_stdGaussian, norm_smul, ← Complex.ofReal_pow, mul_pow, Real.norm_eq_abs, sq_abs]
  push_cast
  congr 1; ring

/-- **The exact formula**, for both signs of the exponent. -/
theorem exp_sq_of_varEq (hG : HasGaussianLaw G P) (h0 : ∫ ω, G ω ∂P = 0) (hv : VarEq G P σ) {s : ℝ} (hs : 2 * s * σ ^ 2 < 1) :
    Integrable (fun ω => Real.exp (s * ‖G ω‖ ^ 2)) P ∧ ∫ ω, Real.exp (s * ‖G ω‖ ^ 2) ∂P = (1 - 2 * s * σ ^ 2) ^ (-(m : ℝ) / 2) := by
  have hf : Continuous fun x : EuclideanSpace ℝ (Fin m) => Real.exp (s * ‖x‖ ^ 2) := by fun_prop
  have hσ : AEMeasurable (fun x : EuclideanSpace ℝ (Fin m) => σ • x) (stdGaussian _) := by fun_prop
  have e : ∀ x : EuclideanSpace ℝ (Fin m), Real.exp (s * ‖σ • x‖ ^ 2) = Real.exp (s * σ ^ 2 * ‖x‖ ^ 2) := by
    intro x; rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_assoc]
  have key := exp_sq_std m (s := s * σ ^ 2) (by linarith)
  constructor
  · have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin m) => Real.exp (s * ‖x‖ ^ 2)) (P.map G) := by
      rw [map_eq_of_varEq hG h0 hv, integrable_map_measure hf.aestronglyMeasurable hσ]
      simpa only [Function.comp_def, e] using key.1
    exact (integrable_map_measure hf.aestronglyMeasurable hG.aemeasurable).1 h1
  · rw [← integral_map (f := fun x => Real.exp (s * ‖x‖ ^ 2)) hG.aemeasurable hf.aestronglyMeasurable, map_eq_of_varEq hG h0 hv, integral_map hσ hf.aestronglyMeasurable]
    simp only [e]
    rw [key.2]
    congr 1; ring

/-- Independent `N(0,σ²)` coordinates give a centered Gaussian vector with `Var⟪t,G⟫ = σ²|t|²`. -/
theorem varEq_of_iIndepFun (hi : iIndepFun (fun i ω => G ω i) P) (hl : ∀ i, HasLaw (fun ω => G ω i) (gaussianReal 0 (σ ^ 2).toNNReal) P) :
    HasGaussianLaw G P ∧ ∫ ω, G ω ∂P = 0 ∧ VarEq G P σ := by
  have hP := hi.isProbabilityMeasure
  have hg : ∀ i, HasGaussianLaw (fun ω => G ω i) P := fun i => (hl i).hasGaussianLaw
  have h1 : HasGaussianLaw G P := (iIndepFun.hasGaussianLaw hg hi).toLp_pi 2
  have hmean : ∀ i, ∫ ω, G ω i ∂P = 0 := fun i => by
    rw [(hl i).integral_eq, integral_id_gaussianReal]
  refine ⟨h1, ?_, fun t => ?_⟩
  · ext i
    have := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).integral_comp_comm h1.integrable
    simpa [hmean i] using this.symm
  · have e : (fun ω => ⟪t, G ω⟫) = ∑ i, fun ω => t i * G ω i := by
      ext ω; simp [PiLp.inner_apply, mul_comm]
    have hvar : ∀ i, Var[fun ω => G ω i; P] = σ ^ 2 := fun i => by
      rw [(hl i).variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ (sq_nonneg σ)]
    rw [e, IndepFun.variance_sum (fun i _ => (hg i).memLp_two.const_mul _) fun i _ j _ hij => (hi.indepFun hij).comp (measurable_const_mul (t i)) (measurable_const_mul (t j))]
    simp only [variance_const_mul, hvar]
    rw [← Finset.sum_mul, ← EuclideanSpace.real_norm_sq_eq, mul_comm]

/-! ### Part (a) -/

/-- `E e^{sX} = e^{s² Var X/2}` in `[0,∞]`. -/
theorem lintegral_exp_mul {X : Ω → ℝ} (hX : HasGaussianLaw X P) (h0 : ∫ ω, X ω ∂P = 0) (s : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (s * X ω)) ∂P = ENNReal.ofReal (Real.exp (s ^ 2 * Var[X; P] / 2)) := by
  have hl := hX.map_eq_gaussianReal
  rw [h0] at hl
  have hi : Integrable (fun ω => Real.exp (s * X ω)) P := by
    have := integrable_exp_mul_gaussianReal (μ := 0) (v := Var[X; P].toNNReal) s
    rw [← hl] at this
    exact (integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop)) hX.aemeasurable).1 this
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  congr 1
  have := mgf_gaussianReal ⟨hX.aemeasurable, hl⟩ s
  rw [mgf] at this
  rw [this, Real.coe_toNNReal _ (variance_nonneg _ _)]
  congr 1; ring

/-- **H3 (a)** with the integrability. -/
theorem exp_sq_le (hG : HasGaussianLaw G P) (h0 : ∫ ω, G ω ∂P = 0) (hv : VarLE G P σ) {c : ℝ} (hc : 0 ≤ c) (hs : 2 * c * σ ^ 2 < 1) :
    Integrable (fun ω => Real.exp (c * ‖G ω‖ ^ 2)) P ∧ ∫ ω, Real.exp (c * ‖G ω‖ ^ 2) ∂P ≤ (1 - 2 * c * σ ^ 2) ^ (-(m : ℝ) / 2) := by
  have := hG.isProbabilityMeasure
  have hs' : 2 * (c * σ ^ 2) < 1 := by linarith
  have key := exp_sq_std m hs'
  have hf : Measurable fun x : EuclideanSpace ℝ (Fin m) => ENNReal.ofReal (Real.exp (c * ‖x‖ ^ 2)) := by fun_prop
  have hc2 : √(2 * c) ^ 2 = 2 * c := Real.sq_sqrt (by linarith)
  have step1 : ∀ g : EuclideanSpace ℝ (Fin m), ENNReal.ofReal (Real.exp (c * ‖g‖ ^ 2)) = ∫⁻ x : EuclideanSpace ℝ (Fin m), ENNReal.ofReal (Real.exp (√(2 * c) * ⟪x, g⟫)) ∂(stdGaussian _) := by
    intro g
    have hid : HasGaussianLaw (id : EuclideanSpace ℝ (Fin m) → _) (stdGaussian (EuclideanSpace ℝ (Fin m))) := IsGaussian.hasGaussianLaw_id
    have hL : HasGaussianLaw (fun x : EuclideanSpace ℝ (Fin m) => ⟪x, g⟫) (stdGaussian (EuclideanSpace ℝ (Fin m))) := by
      simpa only [innerSL_apply_apply, real_inner_comm, id] using hid.map_fun (innerSL ℝ g)
    have hz : ∫ x : EuclideanSpace ℝ (Fin m), ⟪x, g⟫ ∂(stdGaussian _) = 0 := by
      simpa only [innerSL_apply_apply, real_inner_comm] using integral_strongDual_stdGaussian (innerSL ℝ g)
    have hvar : Var[fun x : EuclideanSpace ℝ (Fin m) => ⟪x, g⟫; stdGaussian _] = ‖g‖ ^ 2 := by
      have := variance_dual_stdGaussian (innerSL ℝ g)
      rw [innerSL_apply_norm] at this
      rw [← this]
      congr 1; ext x; simp [real_inner_comm]
    rw [lintegral_exp_mul hL hz, hvar, hc2]
    congr 2; ring
  have step2 : ∀ x : EuclideanSpace ℝ (Fin m), ∫⁻ g, ENNReal.ofReal (Real.exp (√(2 * c) * ⟪x, g⟫)) ∂(P.map G) ≤ ENNReal.ofReal (Real.exp (c * σ ^ 2 * ‖x‖ ^ 2)) := by
    intro x
    have hL : HasGaussianLaw (fun ω => ⟪x, G ω⟫) P := by simpa only [innerSL_apply_apply] using hG.map_fun (innerSL ℝ x)
    rw [lintegral_map' (Measurable.aemeasurable (by fun_prop)) hG.aemeasurable, lintegral_exp_mul hL (integral_inner_zero hG h0 x), hc2]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    nlinarith [mul_le_mul_of_nonneg_left (hv x) hc]
  have main : ∫⁻ ω, ENNReal.ofReal (Real.exp (c * ‖G ω‖ ^ 2)) ∂P ≤ ENNReal.ofReal ((1 - 2 * c * σ ^ 2) ^ (-(m : ℝ) / 2)) := by
    have := hG.isGaussian_map
    calc _ = ∫⁻ g, ENNReal.ofReal (Real.exp (c * ‖g‖ ^ 2)) ∂(P.map G) := (lintegral_map' hf.aemeasurable hG.aemeasurable).symm
      _ = ∫⁻ g, ∫⁻ x : EuclideanSpace ℝ (Fin m), ENNReal.ofReal (Real.exp (√(2 * c) * ⟪x, g⟫)) ∂(stdGaussian _) ∂(P.map G) := lintegral_congr step1
      _ = ∫⁻ x : EuclideanSpace ℝ (Fin m), ∫⁻ g, ENNReal.ofReal (Real.exp (√(2 * c) * ⟪x, g⟫)) ∂(P.map G) ∂(stdGaussian _) :=
        lintegral_lintegral_swap (Measurable.aemeasurable (by unfold Function.uncurry; fun_prop))
      _ ≤ ∫⁻ x : EuclideanSpace ℝ (Fin m), ENNReal.ofReal (Real.exp (c * σ ^ 2 * ‖x‖ ^ 2)) ∂(stdGaussian _) := lintegral_mono step2
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal key.1 (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le), key.2, ← mul_assoc]
  have hmeas : AEStronglyMeasurable (fun ω => Real.exp (c * ‖G ω‖ ^ 2)) P := by
    have := hG.aemeasurable
    exact AEMeasurable.aestronglyMeasurable (by fun_prop)
  have hnn : 0 ≤ᵐ[P] fun ω => Real.exp (c * ‖G ω‖ ^ 2) := Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le
  refine ⟨⟨hmeas, (hasFiniteIntegral_iff_ofReal hnn).2 (main.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas]
  exact ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg (by linarith) _) main

/-! ### Part (c) -/

/-- **H3 (c)** with the integrability. -/
theorem pow_norm_le (hG : HasGaussianLaw G P) (h0 : ∫ ω, G ω ∂P = 0) (hv : VarLE G P σ) (hm : 1 ≤ m) {θ : ℝ} (hθ : 0 ≤ θ) :
    Integrable (fun ω => (1 + 2 * θ * ‖G ω‖ / √m) ^ m) P ∧ ∫ ω, (1 + 2 * θ * ‖G ω‖ / √m) ^ m ∂P ≤ Real.exp ((4 * θ ^ 2 * σ ^ 2 + 1 / 2) * m) := by
  have := hG.isProbabilityMeasure
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hsm : 0 < √(m : ℝ) := Real.sqrt_pos.2 hm0
  have hmeas : AEStronglyMeasurable (fun ω => (1 + 2 * θ * ‖G ω‖ / √m) ^ m) P := by
    have := hG.aemeasurable
    exact AEMeasurable.aestronglyMeasurable (by fun_prop)
  obtain ⟨c, hc, hcs, hbd⟩ : ∃ c : ℝ, 0 ≤ c ∧ 2 * c * σ ^ 2 ≤ 1 / 2 ∧
      ∀ᵐ ω ∂P, (1 + 2 * θ * ‖G ω‖ / √m) ^ m ≤ Real.exp (4 * θ ^ 2 * σ ^ 2 * m) * Real.exp (c * ‖G ω‖ ^ 2) := by
    rcases eq_or_ne σ 0 with rfl | hσ
    · refine ⟨0, le_rfl, by norm_num, ?_⟩
      have hv0 : VarEq G P 0 := fun t => le_antisymm (hv t) (by simp [variance_nonneg])
      have hl := map_eq_of_varEq hG h0 hv0
      have hz : ∀ᵐ g ∂(P.map G), g = 0 := by
        rw [hl]
        refine (ae_map_iff (f := fun x : EuclideanSpace ℝ (Fin m) => (0 : ℝ) • x) (by fun_prop) (measurableSet_singleton 0)).2 (Filter.Eventually.of_forall fun x => ?_)
        exact zero_smul ℝ x
      filter_upwards [ae_of_ae_map hG.aemeasurable hz] with ω hω
      simp [hω]
    · have hσ2 : 0 < σ ^ 2 := by positivity
      refine ⟨1 / (4 * σ ^ 2), by positivity, by field_simp; norm_num, Filter.Eventually.of_forall fun ω => ?_⟩
      rw [← Real.exp_add]
      have h1 : 1 + 2 * θ * ‖G ω‖ / √m ≤ Real.exp (2 * θ * ‖G ω‖ / √m) := by linarith [Real.add_one_le_exp (2 * θ * ‖G ω‖ / √m)]
      refine (pow_le_pow_left₀ (by positivity) h1 m).trans ?_
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have h2 : (m : ℝ) * (2 * θ * ‖G ω‖ / √m) = 2 * (2 * θ * |σ| * √m) * (‖G ω‖ / (2 * |σ|)) := by
        have := abs_pos.2 hσ
        have hq : √(m : ℝ) ^ 2 = m := Real.sq_sqrt hm0.le
        field_simp
        rw [hq]; ring
      have h3 : 4 * θ ^ 2 * σ ^ 2 * m + 1 / (4 * σ ^ 2) * ‖G ω‖ ^ 2 = (2 * θ * |σ| * √m) ^ 2 + (‖G ω‖ / (2 * |σ|)) ^ 2 := by
        rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt hm0.le]; ring
      rw [h2, h3]
      exact two_mul_le_add_sq _ _
  have ha := exp_sq_le hG h0 hv hc (by linarith)
  have hint := ha.1.const_mul (Real.exp (4 * θ ^ 2 * σ ^ 2 * m))
  have hi : Integrable (fun ω => (1 + 2 * θ * ‖G ω‖ / √m) ^ m) P := by
    refine hint.mono' hmeas (hbd.mono fun ω hω => ?_)
    rwa [Real.norm_of_nonneg (by positivity)]
  refine ⟨hi, (integral_mono_ae hi hint hbd).trans ?_⟩
  rw [integral_const_mul, add_mul, Real.exp_add]
  refine mul_le_mul_of_nonneg_left (ha.2.trans ?_) (Real.exp_pos _).le
  have h4 : (1 - 2 * c * σ ^ 2) ^ (-(m : ℝ) / 2) ≤ (1 / 2 : ℝ) ^ (-(m : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by linarith)
  refine h4.trans ?_
  rw [Real.rpow_def_of_pos (by norm_num)]
  refine Real.exp_le_exp.2 ?_
  rw [one_div, Real.log_inv]
  nlinarith [Real.log_two_lt_d9]

/-- Centered in every direction is centered. -/
theorem integral_eq_zero_of_inner (hG : HasGaussianLaw G P) (h0 : ∀ t, ∫ ω, ⟪t, G ω⟫ ∂P = 0) : ∫ ω, G ω ∂P = 0 := by
  have h := h0 (∫ ω, G ω ∂P)
  rwa [integral_inner hG.integrable, inner_self_eq_zero] at h

/-- **Step H3.** -/
theorem main_H3 : StH3 := by
  intro m Ω _ P _ G σ _ _ hG h0' hv
  have h0 := integral_eq_zero_of_inner hG h0'
  refine ⟨fun c hc hs => ?_, fun hv' c hc => ?_, fun θ hθ => ?_⟩
  · have h := exp_sq_le hG h0 hv hc hs
    rw [← ofReal_integral_eq_lintegral_ofReal h.1 (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal h.2
  · have h := (exp_sq_of_varEq hG h0 hv' (s := -c) (by nlinarith [mul_nonneg hc (sq_nonneg σ)])).2
    simp only [neg_mul, mul_neg, sub_neg_eq_add] at h
    exact h
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have h := pow_norm_le hG h0 hv hm hθ
      rw [← ofReal_integral_eq_lintegral_ofReal h.1 (Filter.Eventually.of_forall fun _ => by positivity)]
      exact ENNReal.ofReal_le_ofReal h.2

end ThickPoints.Ha
