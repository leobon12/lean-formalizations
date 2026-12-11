import Mathlib

/-!
# The Gaussian integral of Lemma 4.1 (T3, Step 3)

* `lintegral_exp_neg_sq_sub`: the Cauchy–Schlömilch identity `∫_0^∞ e^{-(bw - a/w)²} dw = √π/(2b)`;
* `lintegral_bessel`: `∫_0^∞ v^{-1/2} e^{-a²/v - b²v} dv = √π b⁻¹ e^{-2ab}`;
* `lintegral_resolvent`: the resolvent density `u_λ` of Brownian motion with drift;
* `lintegral_resolvent_tail_le`: `∫_0^∞ e^{-λv} E[1 ∧ (c e^{X_v})^{-q}] dv ≤ k⁻¹ (s⁻¹ + (q-s)⁻¹) c^{-s}` for `X_v ∼ N(-Dv, γ²v)`, for every `c > 0`.

The blueprint splits on the sign of `log c`. Here `u_λ(x) ≤ k⁻¹ e^{sx}` for all `x` gives one computation for all `c > 0`. Everything is in `ℝ≥0∞`, so no integrability
needs checking.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings.Normalizer

/-- `∫_ℝ e^{-t²} dt = √π`, in `ℝ≥0∞`. -/
lemma lintegral_exp_neg_sq : ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-t ^ 2)) = ENNReal.ofReal (Real.sqrt Real.pi) := by
  have h1 : Integrable fun t : ℝ => Real.exp (-t ^ 2) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  have h2 := ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun t => (Real.exp_pos _).le)
  rw [← h2]
  congr 1
  have h3 := integral_gaussian (1 : ℝ)
  simpa using h3

variable {a b : ℝ}

/-- The increasing map `w ↦ bw - a/w` of `(0,∞)` onto `ℝ`. -/
lemma image_sub_div (ha : 0 < a) (hb : 0 < b) : (fun w : ℝ => b * w - a / w) '' Ioi 0 = univ := by
  refine eq_univ_of_forall fun t => ?_
  -- the positive root of `b w² - t w - a = 0`
  have hdisc : 0 ≤ t ^ 2 + 4 * b * a := by positivity
  set r := Real.sqrt (t ^ 2 + 4 * b * a) with hr
  have hr2 : r ^ 2 = t ^ 2 + 4 * b * a := Real.sq_sqrt hdisc
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrt : |t| < r := by
    apply Real.lt_sqrt_of_sq_lt
    rw [sq_abs]
    have : 0 < 4 * b * a := by positivity
    linarith
  have hpos : 0 < t + r := by linarith [neg_abs_le t]
  refine ⟨(t + r) / (2 * b), div_pos hpos (by positivity), ?_⟩
  have hb' := hb.ne'
  have hne : t + r ≠ 0 := hpos.ne'
  show b * ((t + r) / (2 * b)) - a / ((t + r) / (2 * b)) = t
  field_simp
  nlinarith

lemma injOn_sub_div (ha : 0 < a) (hb : 0 < b) : InjOn (fun w : ℝ => b * w - a / w) (Ioi 0) := by
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  simp only at hxy
  have hb' := hb.ne'
  field_simp at hxy
  have h : (x - y) * (b * x * y + a) = 0 := by nlinarith
  rcases mul_eq_zero.1 h with h | h
  · linarith
  · have : 0 < b * x * y + a := by positivity
    linarith

/-- **Cauchy–Schlömilch.** -/
theorem lintegral_exp_neg_sq_sub (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(b * w - a / w) ^ 2)) =
      ENNReal.ofReal (Real.sqrt Real.pi / (2 * b)) := by
  set h : ℝ → ℝ≥0∞ := fun w => ENNReal.ofReal (Real.exp (-(b * w - a / w) ^ 2)) with hh
  have hhm : Measurable h := by
    simp only [hh]
    fun_prop
  set H := ∫⁻ w in Ioi (0 : ℝ), h w with hH
  -- the substitution `t = bw - a/w`
  have h1 : ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (b + a / w ^ 2) * h w = ENNReal.ofReal (Real.sqrt Real.pi) := by
    have hd : ∀ w ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun w : ℝ => b * w - a / w) (b + a / w ^ 2) (Ioi 0) w := by
      intro w hw
      have hw0 : w ≠ 0 := (show (0 : ℝ) < w from hw).ne'
      have e1 : HasDerivAt (fun w : ℝ => b * w) b w := by simpa using (hasDerivAt_id w).const_mul b
      have e2 : HasDerivAt (fun w : ℝ => a / w) (-a / w ^ 2) w := by
        have := (hasDerivAt_inv hw0).const_mul a
        simpa [div_eq_mul_inv, neg_div, mul_neg] using this
      have e3 := (e1.sub e2).hasDerivWithinAt (s := Ioi 0)
      have e4 : b + a / w ^ 2 = b - -a / w ^ 2 := by ring
      rw [e4]
      exact e3
    have := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd (injOn_sub_div ha hb)
      (fun t => ENNReal.ofReal (Real.exp (-t ^ 2)))
    rw [image_sub_div ha hb, Measure.restrict_univ, lintegral_exp_neg_sq] at this
    rw [this]
    refine setLIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
    have hw0 : (0 : ℝ) < w := hw
    have : 0 ≤ b + a / w ^ 2 := by positivity
    simp only [abs_of_nonneg this, hh]
  -- the involution `w ↦ a/(bw)`
  have h2 : H = ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (a / (b * w ^ 2)) * h w := by
    have hd : ∀ w ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun w : ℝ => a / (b * w)) (-(a / (b * w ^ 2))) (Ioi 0) w := by
      intro w hw
      have hw0 : w ≠ 0 := (show (0 : ℝ) < w from hw).ne'
      have hb' := hb.ne'
      have e2 : HasDerivAt (fun w : ℝ => a / (b * w)) (-(a / (b * w ^ 2))) w := by
        have h3 : HasDerivAt (fun w : ℝ => b * w) b w := by simpa using (hasDerivAt_id w).const_mul b
        have h4 := (hasDerivAt_const w a).div h3 (mul_ne_zero hb' hw0)
        have e5 : -(a / (b * w ^ 2)) = (0 * (b * w) - a * b) / (b * w) ^ 2 := by
          field_simp
          ring
        rw [e5]
        exact h4
      exact e2.hasDerivWithinAt
    have hinj : InjOn (fun w : ℝ => a / (b * w)) (Ioi 0) := by
      intro x hx y hy hxy
      have hx' : 0 < x := hx
      have hy' : 0 < y := hy
      simp only at hxy
      have hb' := hb.ne'
      have ha' := ha.ne'
      field_simp at hxy
      linarith
    have himg : (fun w : ℝ => a / (b * w)) '' Ioi 0 = Ioi 0 := by
      ext t
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hw' : 0 < w := hw
        show 0 < a / (b * w)
        positivity
      · intro ht
        have ht' : 0 < t := ht
        refine ⟨a / (b * t), show 0 < a / (b * t) by positivity, ?_⟩
        have hb' := hb.ne'
        have ha' := ha.ne'
        have ht0 := ht'.ne'
        field_simp
    have := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hinj h
    rw [himg] at this
    rw [hH, this]
    refine setLIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
    have hw0 : (0 : ℝ) < w := hw
    have hpos : 0 < a / (b * w ^ 2) := by positivity
    rw [abs_neg, abs_of_pos hpos]
    congr 1
    simp only [hh]
    congr 2
    have hb' := hb.ne'
    have ha' := ha.ne'
    have hw' := hw0.ne'
    field_simp
    ring
  -- adding up
  have h3 : ENNReal.ofReal b * H + ENNReal.ofReal b * H = ENNReal.ofReal (Real.sqrt Real.pi) := by
    nth_rewrite 2 [h2]
    rw [hH, ← lintegral_const_mul _ hhm, ← lintegral_const_mul _ (by fun_prop), ← lintegral_add_left (by fun_prop), ← h1]
    refine setLIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
    have hw0 : (0 : ℝ) < w := hw
    rw [← mul_assoc, ← add_mul, ← ENNReal.ofReal_mul hb.le, ← ENNReal.ofReal_add hb.le (by positivity)]
    congr 2
    have hb' := hb.ne'
    field_simp
  have h4 : ENNReal.ofReal (2 * b) * H = ENNReal.ofReal (Real.sqrt Real.pi) := by
    rw [← h3, ← add_mul, ← ENNReal.ofReal_add hb.le hb.le]
    congr 2
    ring
  have h2b : ENNReal.ofReal (2 * b) ≠ 0 := by simp [hb]
  have h2bt : ENNReal.ofReal (2 * b) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [show H = (ENNReal.ofReal (2 * b))⁻¹ * (ENNReal.ofReal (2 * b) * H) by
    rw [← mul_assoc, ENNReal.inv_mul_cancel h2b h2bt, one_mul], h4, div_eq_mul_inv, mul_comm,
    ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_inv_of_pos (by positivity)]

/-- **The Bessel-type integral.** -/
theorem lintegral_bessel (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (Real.sqrt v)⁻¹ * ENNReal.ofReal (Real.exp (-a ^ 2 / v - b ^ 2 * v)) =
      ENNReal.ofReal (Real.sqrt Real.pi / b * Real.exp (-(2 * a * b))) := by
  have hd : ∀ w ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun w : ℝ => w ^ 2) (2 * w) (Ioi 0) w := by
    intro w _
    simpa using (hasDerivAt_pow 2 w).hasDerivWithinAt
  have hinj : InjOn (fun w : ℝ => w ^ 2) (Ioi 0) := by
    intro x hx y hy hxy
    exact (pow_left_inj₀ (le_of_lt hx) (le_of_lt hy) two_ne_zero).1 hxy
  have himg : (fun w : ℝ => w ^ 2) '' Ioi 0 = Ioi 0 := by
    ext t
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact pow_pos (show (0 : ℝ) < w from hw) 2
    · intro ht
      exact ⟨Real.sqrt t, Real.sqrt_pos.2 ht, Real.sq_sqrt (le_of_lt ht)⟩
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hinj
    (fun v => ENNReal.ofReal (Real.sqrt v)⁻¹ * ENNReal.ofReal (Real.exp (-a ^ 2 / v - b ^ 2 * v)))
  rw [himg] at h
  rw [h]
  have hc : ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal |2 * w| * (ENNReal.ofReal (Real.sqrt (w ^ 2))⁻¹ *
      ENNReal.ofReal (Real.exp (-a ^ 2 / w ^ 2 - b ^ 2 * w ^ 2))) =
      ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (2 * Real.exp (-(2 * a * b))) * ENNReal.ofReal (Real.exp (-(b * w - a / w) ^ 2)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
    have hw0 : (0 : ℝ) < w := hw
    rw [Real.sqrt_sq hw0.le, abs_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have e : -a ^ 2 / w ^ 2 - b ^ 2 * w ^ 2 = -(2 * a * b) + -(b * w - a / w) ^ 2 := by
      have hw' := hw0.ne'
      field_simp
      ring
    rw [e, Real.exp_add]
    have hw' := hw0.ne'
    field_simp
  rw [hc, lintegral_const_mul _ (by fun_prop), lintegral_exp_neg_sq_sub ha hb, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hb' := hb.ne'
  field_simp

/-! ### The resolvent of Brownian motion with drift -/

/-- The density of `N(-Dv, σv)` at `x`. -/
noncomputable def driftPDF (D σ v x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * σ * v))⁻¹ * Real.exp (-(x + D * v) ^ 2 / (2 * σ * v))

lemma driftPDF_nonneg (D σ v x : ℝ) : 0 ≤ driftPDF D σ v x := by
  unfold driftPDF
  positivity

lemma measurable_driftPDF (D σ : ℝ) : Measurable fun p : ℝ × ℝ => driftPDF D σ p.1 p.2 := by
  unfold driftPDF
  fun_prop

lemma gaussianPDFReal_eq_driftPDF {D σ v : ℝ} (hσ : 0 < σ) (hv : 0 < v) (x : ℝ) :
    gaussianPDFReal (-D * v) (σ * v).toNNReal x = driftPDF D σ v x := by
  have h : ((σ * v).toNNReal : ℝ) = σ * v := Real.coe_toNNReal _ (by positivity)
  unfold gaussianPDFReal driftPDF
  have e : x - -D * v = x + D * v := by ring
  rw [h, ← mul_assoc, e, ← mul_assoc]

/-- `k = √(D² + 2lσ)`. -/
noncomputable def resK (D σ l : ℝ) : ℝ := Real.sqrt (D ^ 2 + 2 * l * σ)

/-- `s = (k - D)/σ`, the positive root of `Ds + (σ/2)s² = l`. -/
noncomputable def resS (D σ l : ℝ) : ℝ := (resK D σ l - D) / σ

variable {D σ l q c : ℝ}

lemma resK_pos (hσ : 0 < σ) (hl : 0 < l) : 0 < resK D σ l := Real.sqrt_pos.2 (by positivity)

lemma resK_sq (hσ : 0 < σ) (hl : 0 < l) : resK D σ l ^ 2 = D ^ 2 + 2 * l * σ := Real.sq_sqrt (by positivity)

lemma abs_lt_resK (hσ : 0 < σ) (hl : 0 < l) : |D| < resK D σ l := by
  apply Real.lt_sqrt_of_sq_lt
  rw [sq_abs]
  have : 0 < 2 * l * σ := by positivity
  linarith

lemma resS_pos (hσ : 0 < σ) (hl : 0 < l) : 0 < resS D σ l := by
  have := abs_lt_resK (D := D) hσ hl
  have := le_abs_self D
  exact div_pos (by linarith) hσ

/-- `s` solves the quadratic of Lemma 4.1. -/
lemma resS_quadratic (hσ : 0 < σ) (hl : 0 < l) : D * resS D σ l + σ / 2 * resS D σ l ^ 2 = l := by
  have h := resK_sq (D := D) hσ hl
  have hσ' := hσ.ne'
  unfold resS
  field_simp
  nlinarith

/-- **The resolvent density**, for `x ≠ 0`. -/
theorem lintegral_resolvent (hσ : 0 < σ) (hl : 0 < l) {x : ℝ} (hx : x ≠ 0) :
    ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-l * v)) * ENNReal.ofReal (driftPDF D σ v x) =
      ENNReal.ofReal ((resK D σ l)⁻¹ * Real.exp (-(x * D) / σ - |x| * resK D σ l / σ)) := by
  set k := resK D σ l with hk
  have hk0 : 0 < k := resK_pos hσ hl
  have hk2 : k ^ 2 = D ^ 2 + 2 * l * σ := resK_sq hσ hl
  have h2σ : 0 < 2 * σ := by positivity
  set t := Real.sqrt (2 * σ) with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 h2σ
  have ht2 : t ^ 2 = 2 * σ := Real.sq_sqrt h2σ.le
  set a := |x| / t with ha
  set b := k / t with hb
  have ha0 : 0 < a := div_pos (abs_pos.2 hx) ht0
  have hb0 : 0 < b := div_pos hk0 ht0
  set C := (Real.sqrt Real.pi * t)⁻¹ * Real.exp (-(x * D) / σ) with hC
  have hC0 : 0 ≤ C := by positivity
  have hpt : ∀ v ∈ Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-l * v)) * ENNReal.ofReal (driftPDF D σ v x) =
      ENNReal.ofReal C * (ENNReal.ofReal (Real.sqrt v)⁻¹ * ENNReal.ofReal (Real.exp (-a ^ 2 / v - b ^ 2 * v))) := by
    intro v hv
    have hv0 : (0 : ℝ) < v := hv
    have hsq : Real.sqrt (2 * Real.pi * σ * v) = Real.sqrt Real.pi * t * Real.sqrt v := by
      rw [ht, ← Real.sqrt_mul Real.pi_pos.le, ← Real.sqrt_mul (by positivity)]
      congr 1
      ring
    have hexp : -l * v + -(x + D * v) ^ 2 / (2 * σ * v) = -(x * D) / σ + (-a ^ 2 / v - b ^ 2 * v) := by
      have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
      simp only [ha, hb, div_pow, hx2, hk2, ht2]
      have hσ' := hσ.ne'
      have hv' := hv0.ne'
      field_simp
      ring
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC0]
    congr 1
    unfold driftPDF
    rw [hsq, hC]
    have e1 : Real.exp (-l * v) * ((Real.sqrt Real.pi * t * Real.sqrt v)⁻¹ * Real.exp (-(x + D * v) ^ 2 / (2 * σ * v))) =
        (Real.sqrt Real.pi * t * Real.sqrt v)⁻¹ * Real.exp (-l * v + -(x + D * v) ^ 2 / (2 * σ * v)) := by
      rw [Real.exp_add]
      ring
    rw [e1, hexp, Real.exp_add, mul_inv, mul_inv]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hpt, lintegral_const_mul _ (by fun_prop), lintegral_bessel ha0 hb0,
    ← ENNReal.ofReal_mul hC0]
  congr 1
  have e2 : 2 * a * b = |x| * k / σ := by
    simp only [ha, hb]
    have hσ' := hσ.ne'
    have ht' := ht0.ne'
    field_simp
    rw [ht2]
  rw [e2, hC]
  have e3 : Real.exp (-(x * D) / σ - |x| * k / σ) = Real.exp (-(x * D) / σ) * Real.exp (-(|x| * k / σ)) := by
    rw [← Real.exp_add]
    congr 1
  rw [e3, hb]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have ht' := ht0.ne'
  have hk' := hk0.ne'
  field_simp

/-- `u_λ(x) ≤ k⁻¹ e^{sx}`, for `x ≠ 0`. -/
theorem lintegral_resolvent_le (hσ : 0 < σ) (hl : 0 < l) {x : ℝ} (hx : x ≠ 0) :
    ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-l * v)) * ENNReal.ofReal (driftPDF D σ v x) ≤
      ENNReal.ofReal ((resK D σ l)⁻¹ * Real.exp (resS D σ l * x)) := by
  rw [lintegral_resolvent hσ hl hx]
  refine ENNReal.ofReal_le_ofReal ?_
  have hk0 : 0 < resK D σ l := resK_pos hσ hl
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (inv_nonneg.2 hk0.le)
  have h1 : -x ≤ |x| := neg_le_abs x
  have h2 : -x * resK D σ l ≤ |x| * resK D σ l := mul_le_mul_of_nonneg_right h1 hk0.le
  unfold resS
  have e : -(x * D) / σ - |x| * resK D σ l / σ = (-(x * D) - |x| * resK D σ l) / σ := by ring
  rw [e, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hσ.le
  nlinarith

/-- `∫ e^{sy} (1 ∧ e^{-qy}) dy = s⁻¹ + (q-s)⁻¹`. -/
theorem lintegral_exp_mul_min_le {s : ℝ} (hs : 0 < s) (hq : s < q) :
    ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (s * y) * min 1 (Real.exp (-q * y))) ≤ ENNReal.ofReal (s⁻¹ + (q - s)⁻¹) := by
  have hq0 : 0 < q := hs.trans hq
  have hts : 0 < q - s := sub_pos.2 hq
  have hm : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (s * y) * min 1 (Real.exp (-q * y))) := by fun_prop
  rw [← lintegral_add_compl _ (measurableSet_Iic (a := (0 : ℝ))), compl_Iic]
  have h1 : ∫⁻ y in Iic (0 : ℝ), ENNReal.ofReal (Real.exp (s * y) * min 1 (Real.exp (-q * y))) = ENNReal.ofReal s⁻¹ := by
    have e1 : ∀ y ∈ Iic (0 : ℝ), ENNReal.ofReal (Real.exp (s * y) * min 1 (Real.exp (-q * y))) = ENNReal.ofReal (Real.exp (s * y)) := by
      intro y hy
      have hy' : y ≤ 0 := hy
      have : 1 ≤ Real.exp (-q * y) := Real.one_le_exp (by nlinarith)
      rw [min_eq_left this, mul_one]
    rw [setLIntegral_congr_fun measurableSet_Iic e1, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Iic hs 0)
      (ae_of_all _ fun y => (Real.exp_pos _).le), integral_exp_mul_Iic hs 0]
    simp [one_div]
  have h2 : ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (s * y) * min 1 (Real.exp (-q * y))) = ENNReal.ofReal (q - s)⁻¹ := by
    have hneg : (s - q) < 0 := by linarith
    have e1 : ∀ y ∈ Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (s * y) * min 1 (Real.exp (-q * y))) = ENNReal.ofReal (Real.exp ((s - q) * y)) := by
      intro y hy
      have hy' : 0 < y := hy
      have : Real.exp (-q * y) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      rw [min_eq_right this, ← Real.exp_add]
      congr 2
      ring
    rw [setLIntegral_congr_fun measurableSet_Ioi e1, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi hneg 0)
      (ae_of_all _ fun y => (Real.exp_pos _).le), integral_exp_mul_Ioi hneg 0]
    congr 1
    simp only [mul_zero, Real.exp_zero]
    rw [show s - q = -(q - s) by ring, div_neg, neg_div, neg_neg, one_div]
  rw [h1, h2, ENNReal.ofReal_add (inv_nonneg.2 hs.le) (inv_nonneg.2 hts.le)]

/-- The bound of Step 3 of Lemma 4.1, for `X_v ∼ N(-Dv, σv)`, every `c > 0`. -/
theorem lintegral_resolvent_tail_le (hσ : 0 < σ) (hl : 0 < l) (hc : 0 < c) (hq : resS D σ l < q) :
    ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-l * v)) *
        ∫⁻ x, ENNReal.ofReal (min 1 ((c * Real.exp x) ^ (-q))) ∂(gaussianReal (-D * v) (σ * v).toNNReal) ≤
      ENNReal.ofReal ((resK D σ l)⁻¹ * ((resS D σ l)⁻¹ + (q - resS D σ l)⁻¹) * c ^ (-resS D σ l)) := by
  set s := resS D σ l with hs
  set k := resK D σ l with hk
  have hs0 : 0 < s := resS_pos hσ hl
  have hk0 : 0 < k := resK_pos hσ hl
  have hq0 : 0 < q := hs0.trans hq
  set G : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (min 1 ((c * Real.exp x) ^ (-q))) with hG
  have hGm : Measurable G := by
    simp only [hG]
    fun_prop
  -- Tonelli
  have h1 : ∀ v ∈ Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-l * v)) * ∫⁻ x, G x ∂(gaussianReal (-D * v) (σ * v).toNNReal) =
      ∫⁻ x, ENNReal.ofReal (Real.exp (-l * v)) * ENNReal.ofReal (driftPDF D σ v x) * G x := by
    intro v hv
    have hv0 : (0 : ℝ) < v := hv
    have hne : (σ * v).toNNReal ≠ 0 := by
      simpa [Real.toNNReal_eq_zero, not_le] using mul_pos hσ hv0
    rw [gaussianReal_of_var_ne_zero _ hne, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hGm,
      ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal_eq_driftPDF hσ hv0]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi h1]
  have hjoint : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (-l * p.1)) * ENNReal.ofReal (driftPDF D σ p.1 p.2) * G p.2 := by
    have := measurable_driftPDF D σ
    have hg : Measurable fun p : ℝ × ℝ => G p.2 := hGm.comp measurable_snd
    exact ((by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (-l * p.1))).mul
      (ENNReal.measurable_ofReal.comp this)).mul hg
  rw [lintegral_lintegral_swap hjoint.aemeasurable]
  -- the resolvent
  have hb : ∀ᵐ x : ℝ, ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-l * v)) * ENNReal.ofReal (driftPDF D σ v x) * G x ≤
      ENNReal.ofReal (k⁻¹ * Real.exp (s * x)) * G x := by
    have hx0 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [hx0] with x hx
    rw [lintegral_mul_const _ (by
      have := measurable_driftPDF D σ
      have h3 : Measurable fun v : ℝ => driftPDF D σ v x := this.comp (f := fun v : ℝ => (v, x)) (by fun_prop)
      exact (by fun_prop : Measurable fun v : ℝ => ENNReal.ofReal (Real.exp (-l * v))).mul (ENNReal.measurable_ofReal.comp h3))]
    exact mul_le_mul_left (lintegral_resolvent_le hσ hl hx) _
  refine (lintegral_mono_ae hb).trans ?_
  -- translation
  set L := Real.log c with hL
  have hcL : c = Real.exp L := (Real.exp_log hc).symm
  have hpt : ∀ x : ℝ, ENNReal.ofReal (k⁻¹ * Real.exp (s * x)) * G x =
      ENNReal.ofReal (k⁻¹ * c ^ (-s)) * ENNReal.ofReal (Real.exp (s * (x + L)) * min 1 (Real.exp (-q * (x + L)))) := by
    intro x
    simp only [hG]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have e1 : (c * Real.exp x) ^ (-q) = Real.exp (-q * (x + L)) := by
      rw [hcL, ← Real.exp_add, ← Real.exp_mul]
      congr 1
      ring
    have e2 : c ^ (-s) = Real.exp (-s * L) := by
      rw [hcL, ← Real.exp_mul]
      congr 1
      ring
    rw [e1, e2]
    have e3 : Real.exp (s * x) = Real.exp (-s * L) * Real.exp (s * (x + L)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e3]
    ring
  simp_rw [hpt]
  have hm' : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (s * (x + L)) * min 1 (Real.exp (-q * (x + L)))) := by fun_prop
  rw [lintegral_const_mul _ hm']
  have htr : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (s * (x + L)) * min 1 (Real.exp (-q * (x + L)))) =
      ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (s * y) * min 1 (Real.exp (-q * y))) :=
    lintegral_add_right_eq_self (fun y : ℝ => ENNReal.ofReal (Real.exp (s * y) * min 1 (Real.exp (-q * y)))) L
  rw [htr]
  refine (mul_le_mul_right (lintegral_exp_mul_min_le hs0 hq) _).trans (le_of_eq ?_)
  have hts : 0 < q - s := sub_pos.2 hq
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end GMCTilings.Normalizer
