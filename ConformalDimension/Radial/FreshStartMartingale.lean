import ConformalDimension.Radial.FreshStartMarkov
import InteractingSLE.Stochastic.Martingale.OptionalSampling

/-!
# Fresh start (blueprint B, §B3): exponential martingales and optional stopping (Lemma B3.1)

Setting: `V ~ driftBMLaw a 0` on `C([0,∞), ℝ)` with the natural filtration `realFilt`. For `μ ∈ ℝ` put
`c_μ = μ a + μ²/2` (`expRate a μ`).

* (a) `martingale_expMart`: `M^μ_t = e^{μ V_t − c_μ t}` (`expMart a μ t`) is a continuous martingale;
* (b) `martingale_expComp`: `N^μ_t = e^{μ V_t} − c_μ ∫_0^t e^{μ V_s} ds` (`expComp a μ t`, the integral is PB12's
  `fwdA μ V t`) is a continuous martingale;
* (c) `lintegral_expMart_stopped_le`: `E M^μ_σ ≤ 1` for every a.s. finite stopping time `σ`;
  `lintegral_exp_stopped_le`: if `c_μ ≥ 0`, `E e^{μ V_σ} ≤ 1 + c_μ E ∫_0^σ e^{μ V_s} ds`.

The martingale property comes from the simple Markov property (`lintegral_mul_realShift_driftBMLaw`); optional
sampling at the bounded stopping times `σ ∧ n` is InteractingSLE's
`setIntegral_stoppedValue_eq_of_rightContinuous` (Mathlib-only imports); `n → ∞` by Fatou and monotonicity.
(MathFin's `waldExponential_isMartingale` cannot be imported next to GMCTilings: blueprint B §B13.)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace ConformalDimension.Radial

open LBMHigherDim LBMHigherDim.DMS

/-! ### The additive functional `A_t = ∫_0^t e^{μ V_s} ds` -/

theorem continuous_fwdA_uncurry (μ : ℝ) : Continuous fun p : C(ℝ≥0, ℝ) × ℝ => fwdA μ p.1 p.2 := by
  have hev : Continuous fun p : C(ℝ≥0, ℝ) × ℝ => p.1 p.2.toNNReal :=
    continuous_eval.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))
  have hf : Continuous (Function.uncurry fun (V : C(ℝ≥0, ℝ)) (s : ℝ) => Real.exp (μ * V s.toNNReal)) :=
    Real.continuous_exp.comp (continuous_const.mul hev)
  exact intervalIntegral.continuous_parametric_primitive_of_continuous (a₀ := 0) hf

theorem continuous_fwdA (μ : ℝ) (V : C(ℝ≥0, ℝ)) : Continuous (fwdA μ V) :=
  (continuous_fwdA_uncurry μ).comp (continuous_const.prodMk continuous_id)

theorem measurable_fwdA_uncurry (μ : ℝ) : Measurable fun p : C(ℝ≥0, ℝ) × ℝ => fwdA μ p.1 p.2 :=
  (continuous_fwdA_uncurry μ).measurable

theorem measurable_fwdA (μ t : ℝ) : Measurable fun V : C(ℝ≥0, ℝ) => fwdA μ V t :=
  (measurable_fwdA_uncurry μ).comp (measurable_id.prodMk measurable_const)

theorem continuous_expFwd (μ : ℝ) (V : C(ℝ≥0, ℝ)) : Continuous fun s : ℝ => Real.exp (μ * V s.toNNReal) :=
  Real.continuous_exp.comp (continuous_const.mul (V.continuous.comp continuous_real_toNNReal))

theorem fwdA_stopAt (μ : ℝ) (t : ℝ≥0) (V : C(ℝ≥0, ℝ)) : fwdA μ (stopAt t V) t = fwdA μ V t := by
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le (NNReal.coe_nonneg t)] at hs
  simp only [stopAt_apply]
  rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hs.2)]

/-- `A_t` is `realFilt t`-measurable. -/
theorem measurable_fwdA_realFilt (μ : ℝ) (t : ℝ≥0) :
    Measurable[realFilt t] fun V : C(ℝ≥0, ℝ) => fwdA μ V t :=
  measurable_realFilt_of_stopAt (measurable_fwdA μ t) fun V => fwdA_stopAt μ t V

theorem fwdA_zero (μ : ℝ) (V : C(ℝ≥0, ℝ)) : fwdA μ V 0 = 0 := intervalIntegral.integral_same

theorem fwdA_nonneg (μ : ℝ) (V : C(ℝ≥0, ℝ)) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ fwdA μ V t :=
  intervalIntegral.integral_nonneg ht fun _ _ => (Real.exp_pos _).le

theorem fwdA_sub (μ : ℝ) (V : C(ℝ≥0, ℝ)) (s t : ℝ) :
    fwdA μ V t - fwdA μ V s = ∫ r in s..t, Real.exp (μ * V r.toNNReal) :=
  intervalIntegral.integral_interval_sub_left ((continuous_expFwd μ V).intervalIntegrable _ _)
    ((continuous_expFwd μ V).intervalIntegrable _ _)

theorem fwdA_mono (μ : ℝ) (V : C(ℝ≥0, ℝ)) {s t : ℝ} (hst : s ≤ t) : fwdA μ V s ≤ fwdA μ V t := by
  have h := fwdA_sub μ V s t
  have h0 : 0 ≤ ∫ r in s..t, Real.exp (μ * V r.toNNReal) :=
    intervalIntegral.integral_nonneg hst fun _ _ => (Real.exp_pos _).le
  linarith

theorem hasDerivAt_fwdA (μ : ℝ) (V : C(ℝ≥0, ℝ)) (t : ℝ) :
    HasDerivAt (fwdA μ V) (Real.exp (μ * V t.toNNReal)) t :=
  ((continuous_expFwd μ V).integral_hasStrictDerivAt 0 t).hasDerivAt

/-- `ofReal (A_t) = ∫⁻_{(0,t]} e^{μ V_s} ds` for `t ≥ 0`. -/
theorem ofReal_fwdA (μ : ℝ) (V : C(ℝ≥0, ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (fwdA μ V t) = ∫⁻ s in Ioc 0 t, ENNReal.ofReal (Real.exp (μ * V s.toNNReal)) := by
  rw [fwdA, intervalIntegral.integral_of_le ht, ofReal_integral_eq_lintegral_ofReal]
  · exact (continuous_expFwd μ V).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · exact ae_of_all _ fun _ => (Real.exp_pos _).le

/-- `ofReal (A_t − A_s) = ∫⁻_{(s,t]} e^{μ V_r} dr` for `s ≤ t`. -/
theorem ofReal_fwdA_sub (μ : ℝ) (V : C(ℝ≥0, ℝ)) {s t : ℝ} (hst : s ≤ t) :
    ENNReal.ofReal (fwdA μ V t - fwdA μ V s) = ∫⁻ r in Ioc s t, ENNReal.ofReal (Real.exp (μ * V r.toNNReal)) := by
  rw [fwdA_sub, intervalIntegral.integral_of_le hst, ofReal_integral_eq_lintegral_ofReal]
  · exact (continuous_expFwd μ V).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · exact ae_of_all _ fun _ => (Real.exp_pos _).le

theorem measurable_expPath_uncurry' (μ : ℝ) :
    Measurable fun p : C(ℝ≥0, ℝ) × ℝ => ENNReal.ofReal (Real.exp (μ * p.1 p.2.toNNReal)) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_eval_toNNReal_uncurry))

/-! ### The exponential martingale `M^μ` -/

/-- `c_μ = μ a + μ²/2`. -/
noncomputable def expRate (a μ : ℝ) : ℝ := μ * a + μ ^ 2 / 2

/-- `M^μ_t = e^{μ V_t − c_μ t}`. -/
noncomputable def expMart (a μ : ℝ) (t : ℝ≥0) (V : C(ℝ≥0, ℝ)) : ℝ := Real.exp (μ * V t - expRate a μ * t)

variable {a μ : ℝ}

theorem expMart_pos (t : ℝ≥0) (V : C(ℝ≥0, ℝ)) : 0 < expMart a μ t V := Real.exp_pos _

theorem continuous_expMart (V : C(ℝ≥0, ℝ)) : Continuous fun t => expMart a μ t V := by
  unfold expMart; fun_prop

theorem measurable_expMart_realFilt (t : ℝ≥0) : Measurable[realFilt t] (expMart a μ t) :=
  Real.measurable_exp.comp ((measurable_const.mul (measurable_eval_realFilt le_rfl)).sub measurable_const)

theorem measurable_expMart (t : ℝ≥0) : Measurable (expMart a μ t) :=
  (measurable_expMart_realFilt t).mono (realFilt.le t) le_rfl

theorem lintegral_expMart (t : ℝ≥0) :
    ∫⁻ V, ENNReal.ofReal (expMart a μ t V) ∂(driftBMLaw a 0) = 1 := by
  have e : ∀ V : C(ℝ≥0, ℝ), ENNReal.ofReal (expMart a μ t V) =
      ENNReal.ofReal (Real.exp (-(expRate a μ * t))) * ENNReal.ofReal (Real.exp (μ * V t)) := fun V => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, expMart]
    ring_nf
  simp_rw [e]
  rw [lintegral_const_mul (f := fun V : C(ℝ≥0, ℝ) => ENNReal.ofReal (Real.exp (μ * V t))) _
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (measurable_const.mul (continuous_eval_const t).measurable))), lintegral_exp_driftBMLaw,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, expRate]
  simp

theorem integrable_expMart (t : ℝ≥0) : Integrable (expMart a μ t) (driftBMLaw a 0) := by
  refine ⟨(measurable_expMart t).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun V => (expMart_pos t V).le), lintegral_expMart]
  exact ENNReal.one_lt_top

theorem integral_expMart (t : ℝ≥0) : ∫ V, expMart a μ t V ∂(driftBMLaw a 0) = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun V => (expMart_pos t V).le)
    (measurable_expMart t).aestronglyMeasurable, lintegral_expMart]
  simp

theorem expMart_shift {s t : ℝ≥0} (hst : s ≤ t) (V : C(ℝ≥0, ℝ)) :
    expMart a μ t V = expMart a μ s V * expMart a μ (t - s) (realShift s V) := by
  simp only [expMart, realShift_apply, ← Real.exp_add]
  congr 1
  rw [add_tsub_cancel_of_le hst, NNReal.coe_sub hst]
  ring

/-- The martingale property of `M^μ` in set-lintegral form. -/
theorem setLIntegral_expMart {s t : ℝ≥0} (hst : s ≤ t) {A : Set C(ℝ≥0, ℝ)} (hA : MeasurableSet[realFilt s] A) :
    ∫⁻ V in A, ENNReal.ofReal (expMart a μ t V) ∂(driftBMLaw a 0) =
      ∫⁻ V in A, ENNReal.ofReal (expMart a μ s V) ∂(driftBMLaw a 0) := by
  have hAm : MeasurableSet A := realFilt.le s _ hA
  have h1 : Measurable[realFilt s] (A.indicator fun V => ENNReal.ofReal (expMart a μ s V)) :=
    (ENNReal.measurable_ofReal.comp (measurable_expMart_realFilt s)).indicator hA
  have hF : Measurable fun V => ENNReal.ofReal (expMart a μ (t - s) V) :=
    ENNReal.measurable_ofReal.comp (measurable_expMart _)
  have h := lintegral_mul_realShift_driftBMLaw a h1 hF
  rw [lintegral_expMart, mul_one, lintegral_indicator hAm] at h
  rw [← h, ← lintegral_indicator hAm]
  refine lintegral_congr fun V => ?_
  by_cases hV : V ∈ A
  · simp only [indicator_of_mem hV]
    rw [expMart_shift hst V, ENNReal.ofReal_mul (expMart_pos _ _).le]
  · simp [hV]

/-- **Lemma B3.1 (a)**: `M^μ_t = e^{μ V_t − c_μ t}` is a martingale of the natural filtration under `driftBMLaw a 0`. -/
theorem martingale_expMart (a μ : ℝ) : Martingale (expMart a μ) realFilt (driftBMLaw a 0) := by
  refine ⟨fun t => (measurable_expMart_realFilt t).stronglyMeasurable, fun s t hst => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (realFilt.le s) (integrable_expMart t)
    (fun A _ _ => (integrable_expMart s).integrableOn) (fun A hA _ => ?_)
    (measurable_expMart_realFilt s).stronglyMeasurable.aestronglyMeasurable).symm
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun V => (expMart_pos s V).le)
      (measurable_expMart s).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun V => (expMart_pos t V).le)
      (measurable_expMart t).aestronglyMeasurable, setLIntegral_expMart hst hA]

/-! ### The compensated exponential `N^μ` -/

/-- `e^{μ V_t}` restricted to `A ∈ realFilt s`, `t ≥ s`: `E[e^{μ V_t}; A] = e^{c_μ (t − s)} E[e^{μ V_s}; A]`. -/
theorem setLIntegral_exp_eval {s t : ℝ≥0} (hst : s ≤ t) {A : Set C(ℝ≥0, ℝ)} (hA : MeasurableSet[realFilt s] A) :
    ∫⁻ V in A, ENNReal.ofReal (Real.exp (μ * V t)) ∂(driftBMLaw a 0) =
      ENNReal.ofReal (Real.exp (expRate a μ * (t - s : ℝ))) *
        ∫⁻ V in A, ENNReal.ofReal (Real.exp (μ * V s)) ∂(driftBMLaw a 0) := by
  have e : ∀ (r : ℝ≥0) (V : C(ℝ≥0, ℝ)), ENNReal.ofReal (Real.exp (μ * V r)) =
      ENNReal.ofReal (Real.exp (expRate a μ * r)) * ENNReal.ofReal (expMart a μ r V) := fun r V => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, expMart, ← Real.exp_add]
    ring_nf
  have hm : ∀ r : ℝ≥0, Measurable fun V : C(ℝ≥0, ℝ) => ENNReal.ofReal (expMart a μ r V) :=
    fun r => ENNReal.measurable_ofReal.comp (measurable_expMart r)
  simp_rw [e]
  rw [lintegral_const_mul _ (hm t), lintegral_const_mul _ (hm s), setLIntegral_expMart hst hA, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 3
  ring

theorem lintegral_exp_eval (t : ℝ≥0) :
    ∫⁻ V, ENNReal.ofReal (Real.exp (μ * V t)) ∂(driftBMLaw a 0) = ENNReal.ofReal (Real.exp (expRate a μ * t)) := by
  rw [lintegral_exp_driftBMLaw, expRate]

theorem integrable_exp_eval (t : ℝ≥0) : Integrable (fun V : C(ℝ≥0, ℝ) => Real.exp (μ * V t)) (driftBMLaw a 0) := by
  refine ⟨(Real.measurable_exp.comp (measurable_const.mul (continuous_eval_const t).measurable)).aestronglyMeasurable,
    ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun V => (Real.exp_pos _).le), lintegral_exp_eval]
  exact ENNReal.ofReal_lt_top

/-- `E[A_t − A_s; A] = (∫_s^t e^{c_μ (r − s)} dr) E[e^{μ V_s}; A]` for `A ∈ realFilt s`, `s ≤ t`. -/
theorem setLIntegral_fwdA_sub {s t : ℝ≥0} (hst : s ≤ t) {A : Set C(ℝ≥0, ℝ)} (hA : MeasurableSet[realFilt s] A) :
    ∫⁻ V in A, ENNReal.ofReal (fwdA μ V t - fwdA μ V s) ∂(driftBMLaw a 0) =
      ENNReal.ofReal (∫ r in (s : ℝ)..t, Real.exp (expRate a μ * (r - s))) *
        ∫⁻ V in A, ENNReal.ofReal (Real.exp (μ * V s)) ∂(driftBMLaw a 0) := by
  have hst' : (s : ℝ) ≤ t := hst
  have hcont : Continuous fun r : ℝ => Real.exp (expRate a μ * (r - s)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hI : ENNReal.ofReal (∫ r in (s : ℝ)..t, Real.exp (expRate a μ * (r - s))) =
      ∫⁻ r in Ioc (s : ℝ) t, ENNReal.ofReal (Real.exp (expRate a μ * (r - s))) := by
    rw [intervalIntegral.integral_of_le hst']
    exact ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (ae_of_all _ fun _ => (Real.exp_pos _).le)
  simp_rw [ofReal_fwdA_sub μ _ hst']
  rw [lintegral_lintegral_swap ((measurable_expPath_uncurry' μ).aemeasurable), hI,
    ← lintegral_mul_const (f := fun r : ℝ => ENNReal.ofReal (Real.exp (expRate a μ * (r - s)))) _
      (ENNReal.measurable_ofReal.comp hcont.measurable)]
  refine setLIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  have hr0 : 0 ≤ r := (s.2.trans hr.1.le)
  have hsr : s ≤ r.toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr0]; exact hr.1.le
  rw [setLIntegral_exp_eval hsr hA, Real.coe_toNNReal _ hr0]

/-- `c ∫_s^t e^{c (r − s)} dr = e^{c (t − s)} − 1`. -/
theorem mul_integral_exp_mul_sub (c s t : ℝ) :
    c * ∫ r in s..t, Real.exp (c * (r - s)) = Real.exp (c * (t - s)) - 1 := by
  rw [← intervalIntegral.integral_const_mul]
  have h : ∀ x ∈ uIcc s t, HasDerivAt (fun r => Real.exp (c * (r - s))) (c * Real.exp (c * (x - s))) x := by
    intro x _
    have h1 : HasDerivAt (fun r => c * (r - s)) c x := by
      simpa using ((hasDerivAt_id x).sub_const s).const_mul c
    have := h1.exp
    rwa [mul_comm] at this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h]
  · simp
  · exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      (continuous_id.sub continuous_const)))).intervalIntegrable _ _

/-- `N^μ_t = e^{μ V_t} − c_μ ∫_0^t e^{μ V_s} ds`. -/
noncomputable def expComp (a μ : ℝ) (t : ℝ≥0) (V : C(ℝ≥0, ℝ)) : ℝ :=
  Real.exp (μ * V t) - expRate a μ * fwdA μ V t

theorem continuous_expComp (V : C(ℝ≥0, ℝ)) : Continuous fun t => expComp a μ t V := by
  unfold expComp
  have h1 : Continuous fun t : ℝ≥0 => fwdA μ V t := (continuous_fwdA μ V).comp NNReal.continuous_coe
  have h2 : Continuous fun t : ℝ≥0 => Real.exp (μ * V t) := by fun_prop
  exact h2.sub (continuous_const.mul h1)

theorem measurable_expComp_realFilt (t : ℝ≥0) : Measurable[realFilt t] (expComp a μ t) :=
  (Real.measurable_exp.comp (measurable_const.mul (measurable_eval_realFilt le_rfl))).sub
    (measurable_const.mul (measurable_fwdA_realFilt μ t))

theorem lintegral_fwdA_lt_top (t : ℝ≥0) :
    ∫⁻ V, ENNReal.ofReal (fwdA μ V t) ∂(driftBMLaw a 0) < ∞ := by
  have h := setLIntegral_fwdA_sub (a := a) (μ := μ) (by simp : (0 : ℝ≥0) ≤ t) (A := univ) MeasurableSet.univ
  simp only [Measure.restrict_univ, fwdA_zero, sub_zero, NNReal.coe_zero] at h
  rw [h]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  rw [lintegral_exp_eval]
  exact ENNReal.ofReal_lt_top

theorem integrable_fwdA (t : ℝ≥0) : Integrable (fun V : C(ℝ≥0, ℝ) => fwdA μ V t) (driftBMLaw a 0) := by
  refine ⟨(measurable_fwdA μ t).aestronglyMeasurable, ?_⟩
  have h0 : 0 ≤ᵐ[driftBMLaw a 0] fun V => fwdA μ V t := ae_of_all _ fun V => fwdA_nonneg μ V t.2
  rw [hasFiniteIntegral_iff_ofReal h0]
  exact lintegral_fwdA_lt_top t

theorem integrable_expComp (t : ℝ≥0) : Integrable (expComp a μ t) (driftBMLaw a 0) :=
  (integrable_exp_eval t).sub ((integrable_fwdA t).const_mul _)

/-- Real form of `setLIntegral_exp_eval`. -/
theorem setIntegral_exp_eval {s t : ℝ≥0} (hst : s ≤ t) {A : Set C(ℝ≥0, ℝ)} (hA : MeasurableSet[realFilt s] A) :
    ∫ V in A, Real.exp (μ * V t) ∂(driftBMLaw a 0) =
      Real.exp (expRate a μ * (t - s : ℝ)) * ∫ V in A, Real.exp (μ * V s) ∂(driftBMLaw a 0) := by
  have hm : ∀ r : ℝ≥0, Measurable (fun V : C(ℝ≥0, ℝ) => Real.exp (μ * V r)) := fun r =>
    Real.measurable_exp.comp (measurable_const.mul (continuous_eval_const r).measurable)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) (hm t).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) (hm s).aestronglyMeasurable,
    setLIntegral_exp_eval hst hA, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Real form of `setLIntegral_fwdA_sub`. -/
theorem setIntegral_fwdA_sub {s t : ℝ≥0} (hst : s ≤ t) {A : Set C(ℝ≥0, ℝ)} (hA : MeasurableSet[realFilt s] A) :
    ∫ V in A, (fwdA μ V t - fwdA μ V s) ∂(driftBMLaw a 0) =
      (∫ r in (s : ℝ)..t, Real.exp (expRate a μ * (r - s))) * ∫ V in A, Real.exp (μ * V s) ∂(driftBMLaw a 0) := by
  have hst' : (s : ℝ) ≤ t := hst
  have hm : Measurable (fun V : C(ℝ≥0, ℝ) => Real.exp (μ * V s)) :=
    Real.measurable_exp.comp (measurable_const.mul (continuous_eval_const s).measurable)
  have hm' : Measurable (fun V : C(ℝ≥0, ℝ) => fwdA μ V t - fwdA μ V s) :=
    (measurable_fwdA μ t).sub (measurable_fwdA μ s)
  have hI : 0 ≤ ∫ r in (s : ℝ)..t, Real.exp (expRate a μ * (r - s)) :=
    intervalIntegral.integral_nonneg hst' fun _ _ => (Real.exp_pos _).le
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun V => sub_nonneg.2 (fwdA_mono μ V hst'))
      hm'.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) hm.aestronglyMeasurable,
    setLIntegral_fwdA_sub hst hA, ENNReal.toReal_mul, ENNReal.toReal_ofReal hI]

/-- **Lemma B3.1 (b)**: `N^μ_t = e^{μ V_t} − c_μ ∫_0^t e^{μ V_s} ds` is a martingale. -/
theorem martingale_expComp (a μ : ℝ) : Martingale (expComp a μ) realFilt (driftBMLaw a 0) := by
  refine ⟨fun t => (measurable_expComp_realFilt t).stronglyMeasurable, fun s t hst => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (realFilt.le s) (integrable_expComp t)
    (fun A _ _ => (integrable_expComp s).integrableOn) (fun A hA _ => ?_)
    (measurable_expComp_realFilt s).stronglyMeasurable.aestronglyMeasurable).symm
  have hAm : MeasurableSet A := realFilt.le s _ hA
  have he : ∀ r : ℝ≥0, IntegrableOn (fun V : C(ℝ≥0, ℝ) => Real.exp (μ * V r)) A (driftBMLaw a 0) :=
    fun r => (integrable_exp_eval r).integrableOn
  have hf : ∀ r : ℝ≥0, IntegrableOn (fun V : C(ℝ≥0, ℝ) => fwdA μ V r) A (driftBMLaw a 0) :=
    fun r => (integrable_fwdA r).integrableOn
  have h1 := setIntegral_exp_eval (a := a) (μ := μ) hst hA
  have h2 := setIntegral_fwdA_sub (a := a) (μ := μ) hst hA
  have h3 := mul_integral_exp_mul_sub (expRate a μ) s t
  rw [integral_sub (hf t) (hf s)] at h2
  simp only [expComp]
  rw [integral_sub (he s) ((hf s).const_mul _), integral_sub (he t) ((hf t).const_mul _), integral_const_mul,
    integral_const_mul]
  have key : expRate a μ * (∫ V in A, fwdA μ V t ∂driftBMLaw a 0 - ∫ V in A, fwdA μ V s ∂driftBMLaw a 0) =
      (Real.exp (expRate a μ * (t - s : ℝ)) - 1) * ∫ V in A, Real.exp (μ * V s) ∂driftBMLaw a 0 := by
    rw [h2, ← mul_assoc, h3]
  rw [h1]
  linear_combination key

/-! ### Optional stopping (Lemma B3.1 (c)) -/

/-- Optional sampling at the bounded stopping time `σ ∧ n` for a continuous martingale of `realFilt`:
`X_{σ∧n}` is integrable and `E X_{σ∧n} = E X_0`. -/
theorem integral_stopped_min_eq {P : Measure C(ℝ≥0, ℝ)} [IsProbabilityMeasure P] {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hX : Martingale X realFilt P) (hc : ∀ V, Continuous fun t => X t V)
    {σ : C(ℝ≥0, ℝ) → ℝ≥0∞} (hσ : IsStoppingTime realFilt σ) (n : ℝ≥0) :
    Integrable (fun V => X (min (σ V) n).toNNReal V) P ∧
      ∫ V, X (min (σ V) n).toNNReal V ∂P = ∫ V, X 0 V ∂P := by
  have hτ : IsStoppingTime realFilt (fun V => min (σ V) (n : WithTop ℝ≥0)) := hσ.min_const n
  have hrc : ∀ V t, ContinuousWithinAt (X · V) (Ici t) t := fun V _ => (hc V).continuousWithinAt
  have hle : ∀ V, min (σ V) (n : WithTop ℝ≥0) ≤ n := fun V => min_le_right _ _
  have e : stoppedValue X (fun V => min (σ V) (n : WithTop ℝ≥0)) = fun V => X (min (σ V) n).toNNReal V := by
    funext V
    simp only [stoppedValue]
    have h1 : ∀ x : WithTop ℝ≥0, x ≤ (n : WithTop ℝ≥0) → x.untopA = ENNReal.toNNReal x := by
      intro x hx
      induction x with
      | top => exact absurd hx (WithTop.not_top_le_coe n)
      | coe x => rfl
    exact congrArg (fun r => X r V) (h1 _ (min_le_right _ _))
  have hint := (InteractingSLE.tendsto_lintegral_stoppedValue_dyadicUpperTime hX.supermartingale hrc hτ hle).2.1
  have h0 : IsStoppingTime realFilt (fun _ : C(ℝ≥0, ℝ) => ((0 : ℝ≥0) : WithTop ℝ≥0)) := isStoppingTime_const _ 0
  have h := InteractingSLE.setIntegral_stoppedValue_eq_of_rightContinuous hX hrc h0 hτ
    (fun V => by simp) hle (A := univ) MeasurableSet.univ
  rw [e] at hint h
  simp only [Measure.restrict_univ, stoppedValue_const] at h
  exact ⟨hint, h.symm⟩

/-- For `σ < ∞`, the sequence `σ ∧ n` is eventually `σ`. -/
theorem eventually_min_natCast_eq {σ : ℝ≥0∞} (hσ : σ ≠ ⊤) :
    ∀ᶠ n : ℕ in atTop, min σ ((n : ℝ≥0) : ℝ≥0∞) = σ := by
  filter_upwards [eventually_ge_atTop ⌈σ.toReal⌉₊] with n hn
  refine min_eq_left ?_
  rw [← ENNReal.ofReal_toReal hσ, ENNReal.coe_natCast, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal ((Nat.le_ceil _).trans (by exact_mod_cast hn))

/-- **Lemma B3.1 (c), first part**: `E M^μ_σ ≤ 1` for every a.s. finite stopping time `σ`. -/
theorem lintegral_expMart_stopped_le (a μ : ℝ) {σ : C(ℝ≥0, ℝ) → ℝ≥0∞} (hσ : IsStoppingTime realFilt σ)
    (hfin : ∀ᵐ V ∂(driftBMLaw a 0), σ V ≠ ⊤) :
    ∫⁻ V, ENNReal.ofReal (expMart a μ (σ V).toNNReal V) ∂(driftBMLaw a 0) ≤ 1 := by
  set P := driftBMLaw a 0
  have hev : ∀ᵐ V ∂P, ∀ᶠ n : ℕ in atTop, min (σ V) ((n : ℝ≥0) : ℝ≥0∞) = σ V := by
    filter_upwards [hfin] with V hV using eventually_min_natCast_eq hV
  have hτm : ∀ n : ℕ, Measurable fun V => (min (σ V) ((n : ℝ≥0) : ℝ≥0∞)).toNNReal :=
    fun n => ENNReal.measurable_toNNReal.comp ((hσ.min_const (n : ℝ≥0)).measurable')
  have hmeas : ∀ n : ℕ, Measurable fun V => ENNReal.ofReal (expMart a μ (min (σ V) ((n : ℝ≥0) : ℝ≥0∞)).toNNReal V) := by
    intro n
    have hj : Measurable fun p : ℝ≥0 × C(ℝ≥0, ℝ) => expMart a μ p.1 p.2 := by
      unfold expMart
      have : Measurable fun p : ℝ≥0 × C(ℝ≥0, ℝ) => p.2 p.1 :=
        measurable_eval_uncurry.comp (measurable_snd.prodMk measurable_fst)
      fun_prop
    exact ENNReal.measurable_ofReal.comp (hj.comp ((hτm n).prodMk measurable_id))
  have hn : ∀ n : ℕ, ∫⁻ V, ENNReal.ofReal (expMart a μ (min (σ V) ((n : ℝ≥0) : ℝ≥0∞)).toNNReal V) ∂P = 1 := by
    intro n
    obtain ⟨hint, h⟩ := integral_stopped_min_eq (martingale_expMart a μ) continuous_expMart hσ n
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun V => (expMart_pos _ V).le), h,
      integral_expMart]
    simp
  calc ∫⁻ V, ENNReal.ofReal (expMart a μ (σ V).toNNReal V) ∂P
      = ∫⁻ V, liminf (fun n : ℕ => ENNReal.ofReal (expMart a μ (min (σ V) ((n : ℝ≥0) : ℝ≥0∞)).toNNReal V))
          atTop ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hev] with V hV
        refine (Tendsto.liminf_eq ?_).symm
        refine tendsto_nhds_of_eventually_eq ?_
        filter_upwards [hV] with n hn
        rw [hn]
    _ ≤ liminf (fun n : ℕ => ∫⁻ V, ENNReal.ofReal
          (expMart a μ (min (σ V) ((n : ℝ≥0) : ℝ≥0∞)).toNNReal V) ∂P) atTop := lintegral_liminf_le hmeas
    _ = 1 := by simp only [hn, liminf_const]

/-- Optional stopping for `N^μ` at `σ ∧ n`: `E e^{μ V_{σ∧n}} = 1 + c_μ E ∫_0^{σ∧n} e^{μ V_s} ds` (`c_μ ≥ 0`). -/
theorem lintegral_exp_stopped_min_eq (a μ : ℝ) (hc : 0 ≤ expRate a μ) {σ : C(ℝ≥0, ℝ) → ℝ≥0∞}
    (hσ : IsStoppingTime realFilt σ) (n : ℝ≥0) :
    ∫⁻ V, ENNReal.ofReal (Real.exp (μ * V (min (σ V) (n : ℝ≥0∞)).toNNReal)) ∂(driftBMLaw a 0) =
      1 + ENNReal.ofReal (expRate a μ) *
        ∫⁻ V, ENNReal.ofReal (fwdA μ V (min (σ V) (n : ℝ≥0∞)).toNNReal) ∂(driftBMLaw a 0) := by
  obtain ⟨hint, h⟩ := integral_stopped_min_eq (martingale_expComp a μ) continuous_expComp hσ n
  have hτm : Measurable fun V => (min (σ V) (n : ℝ≥0∞)).toNNReal :=
    ENNReal.measurable_toNNReal.comp ((hσ.min_const n).measurable')
  have hτn : ∀ V, ((min (σ V) (n : ℝ≥0∞)).toNNReal : ℝ) ≤ n := fun V => by
    have := ENNReal.toNNReal_mono ENNReal.coe_ne_top (min_le_right (σ V) (n : ℝ≥0∞))
    rw [ENNReal.toNNReal_coe] at this
    exact_mod_cast this
  have hAint : Integrable (fun V => fwdA μ V (min (σ V) (n : ℝ≥0∞)).toNNReal) (driftBMLaw a 0) := by
    refine Integrable.mono' (integrable_fwdA (a := a) (μ := μ) n) ?_ (ae_of_all _ fun V => ?_)
    · exact ((measurable_fwdA_uncurry μ).comp (measurable_id.prodMk
        (measurable_coe_nnreal_real.comp hτm))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (fwdA_nonneg μ V (NNReal.coe_nonneg _))]
      exact fwdA_mono μ V (hτn V)
  have hEint : Integrable (fun V => Real.exp (μ * V (min (σ V) (n : ℝ≥0∞)).toNNReal)) (driftBMLaw a 0) := by
    have := hint.add (hAint.const_mul (expRate a μ))
    refine this.congr (ae_of_all _ fun V => ?_)
    simp only [Pi.add_apply, expComp]
    ring
  have h0 : ∫ V, expComp a μ 0 V ∂(driftBMLaw a 0) = 1 := by
    have : ∀ᵐ V ∂(driftBMLaw a 0), expComp a μ 0 V = 1 := by
      filter_upwards [ae_driftBMLaw_zero a] with V hV
      simp [expComp, hV, fwdA_zero]
    rw [integral_congr_ae this]
    simp
  have hsplit : ∫ V, Real.exp (μ * V (min (σ V) (n : ℝ≥0∞)).toNNReal) ∂(driftBMLaw a 0) =
      1 + expRate a μ * ∫ V, fwdA μ V (min (σ V) (n : ℝ≥0∞)).toNNReal ∂(driftBMLaw a 0) := by
    have e1 : ∫ V, expComp a μ (min (σ V) (n : ℝ≥0∞)).toNNReal V ∂(driftBMLaw a 0) =
        ∫ V, Real.exp (μ * V (min (σ V) (n : ℝ≥0∞)).toNNReal) ∂(driftBMLaw a 0) -
          expRate a μ * ∫ V, fwdA μ V (min (σ V) (n : ℝ≥0∞)).toNNReal ∂(driftBMLaw a 0) := by
      simp only [expComp]
      rw [integral_sub hEint (hAint.const_mul _), integral_const_mul]
    rw [h, h0] at e1
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hEint (ae_of_all _ fun V => (Real.exp_pos _).le), hsplit,
    ENNReal.ofReal_add zero_le_one (mul_nonneg hc (integral_nonneg fun V => fwdA_nonneg μ V (NNReal.coe_nonneg _))),
    ENNReal.ofReal_one, ENNReal.ofReal_mul hc, ofReal_integral_eq_lintegral_ofReal hAint
      (ae_of_all _ fun V => fwdA_nonneg μ V (NNReal.coe_nonneg _))]

/-- **Lemma B3.1 (c), second part**: if `c_μ ≥ 0`, then for every a.s. finite stopping time `σ`,
`E e^{μ V_σ} ≤ 1 + c_μ E ∫_0^σ e^{μ V_s} ds`. -/
theorem lintegral_exp_stopped_le (a μ : ℝ) (hc : 0 ≤ expRate a μ) {σ : C(ℝ≥0, ℝ) → ℝ≥0∞}
    (hσ : IsStoppingTime realFilt σ) (hfin : ∀ᵐ V ∂(driftBMLaw a 0), σ V ≠ ⊤) :
    ∫⁻ V, ENNReal.ofReal (Real.exp (μ * V (σ V).toNNReal)) ∂(driftBMLaw a 0) ≤
      1 + ENNReal.ofReal (expRate a μ) * ∫⁻ V, ENNReal.ofReal (fwdA μ V (σ V).toReal) ∂(driftBMLaw a 0) := by
  have hev : ∀ᵐ V ∂(driftBMLaw a 0), ∀ᶠ n : ℕ in atTop, min (σ V) ((n : ℝ≥0) : ℝ≥0∞) = σ V := by
    filter_upwards [hfin] with V hV using eventually_min_natCast_eq hV
  have hτm : ∀ n : ℕ, Measurable fun V => (min (σ V) ((n : ℝ≥0) : ℝ≥0∞)).toNNReal :=
    fun n => ENNReal.measurable_toNNReal.comp ((hσ.min_const (n : ℝ≥0)).measurable')
  have hev2 : Measurable fun p : ℝ≥0 × C(ℝ≥0, ℝ) => p.2 p.1 :=
    measurable_eval_uncurry.comp (measurable_snd.prodMk measurable_fst)
  have hmeas : ∀ n : ℕ, Measurable fun V : C(ℝ≥0, ℝ) =>
      ENNReal.ofReal (Real.exp (μ * V (min (σ V) ((n : ℝ≥0) : ℝ≥0∞)).toNNReal)) := by
    intro n
    have hj : Measurable fun p : ℝ≥0 × C(ℝ≥0, ℝ) => Real.exp (μ * p.2 p.1) := by fun_prop
    exact ENNReal.measurable_ofReal.comp (hj.comp ((hτm n).prodMk measurable_id))
  have hn : ∀ n : ℕ, ∫⁻ V : C(ℝ≥0, ℝ), ENNReal.ofReal
      (Real.exp (μ * V (min (σ V) ((n : ℝ≥0) : ℝ≥0∞)).toNNReal)) ∂(driftBMLaw a 0) ≤
      1 + ENNReal.ofReal (expRate a μ) * ∫⁻ V, ENNReal.ofReal (fwdA μ V (σ V).toReal) ∂(driftBMLaw a 0) := by
    intro n
    rw [lintegral_exp_stopped_min_eq a μ hc hσ n]
    gcongr 2
    refine lintegral_mono_ae ?_
    filter_upwards [hfin] with V hV
    refine ENNReal.ofReal_le_ofReal (fwdA_mono μ V ?_)
    rw [← ENNReal.coe_toNNReal_eq_toReal]
    exact_mod_cast ENNReal.toNNReal_mono hV (min_le_left _ _)
  calc ∫⁻ V, ENNReal.ofReal (Real.exp (μ * V (σ V).toNNReal)) ∂(driftBMLaw a 0)
      = ∫⁻ V : C(ℝ≥0, ℝ), liminf (fun n : ℕ => ENNReal.ofReal
          (Real.exp (μ * V (min (σ V) ((n : ℝ≥0) : ℝ≥0∞)).toNNReal))) atTop ∂(driftBMLaw a 0) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hev] with V hV
        refine (Tendsto.liminf_eq ?_).symm
        refine tendsto_nhds_of_eventually_eq ?_
        filter_upwards [hV] with n hn
        rw [hn]
    _ ≤ liminf (fun n : ℕ => ∫⁻ V : C(ℝ≥0, ℝ), ENNReal.ofReal
          (Real.exp (μ * V (min (σ V) ((n : ℝ≥0) : ℝ≥0∞)).toNNReal)) ∂(driftBMLaw a 0)) atTop :=
        lintegral_liminf_le hmeas
    _ ≤ 1 + ENNReal.ofReal (expRate a μ) * ∫⁻ V, ENNReal.ofReal (fwdA μ V (σ V).toReal) ∂(driftBMLaw a 0) :=
        liminf_le_of_le (by isBoundedDefault) fun b hb => by
          obtain ⟨n, hn'⟩ := hb.exists
          exact hn'.trans (hn n)

end ConformalDimension.Radial
