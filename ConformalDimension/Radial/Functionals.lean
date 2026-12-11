import ConformalDimension.Radial.Environment
import GMCTilings.Field.RadialInput

/-!
# The radial functionals `J, q, u, t, Y` (blueprint B, Definition B1.3, Lemma B1.4 (a), (b))

On the environment `envSpace d` (`ω = (w, g, ϑ)`), with `0 < a`, `0 < ξ`:
* `goodSet d a = Ω_good = {w(0) = 0, w − a·id sublinear}`: measurable, `θ`-invariant, of full `P₀`-measure;
* `jInt ξ ω t = J_t = ∫_{-∞}^t e^{ξ w(v)} dv` (a Bochner integral, hence total; it is `0` when the integral diverges,
  which never happens on `Ω_good`), `qProc ξ ω t = q(t) = e^{ξ w(t)}/J_t`;
* `uClock ξ a ω t = u(t) = ξ⁻¹ log(J_t/J_0)` on `Ω_good`, junk `u = id` off `Ω_good`;
* `tClock ξ a ω u = t(u) = inf {t : u ≤ u(t)}`, the inverse of `u` (for every `ω`: `u` is an increasing bijection of `ℝ`
  on `Ω_good` and the identity elsewhere, `uIso`);
* `yProc ξ a ω u = Y_u = q(t(u))/ξ²`.

Lemma B1.4 (a): `jInt_pos`, `hasDerivAt_jInt`, `contDiff_jInt`, `tendsto_jInt_atBot`, `tendsto_jInt_atTop`;
(b): `hasDerivAt_uClock`, `uClock_zero`, `strictMono_uClock`, `uIso`, `hasDerivAt_tClock`, `contDiff_uClock`,
`contDiff_tClock`. Cocycles, (c), (e) are in `Radial/Cocycles.lean`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace ConformalDimension.Radial

open HigherDimLQGMetric GMCTilings

variable {d : ℕ}

/-! ### `Ω_good` -/

/-- `Ω_good = {ω : w(0) = 0, w − a·id is sublinear}` (blueprint Definition B1.3). Sublinearity is GMCTilings'
`Cone.IsSublinear`: `∀ ε > 0, ∃ C, |w(v) − a v| ≤ ε|v| + C`, i.e. `(w(v) − a v)/|v| → 0` as `|v| → ∞`. -/
def goodSet (d : ℕ) (a : ℝ) : Set (envSpace d) := {ω | ω.1 0 = 0 ∧ Cone.IsSublinear (driftAdd (-a) ω.1)}

theorem measurableSet_goodSet (a : ℝ) : MeasurableSet (goodSet d a) := by
  refine (measurableSet_eq_fun ((continuous_eval_const (0 : ℝ)).measurable.comp measurable_fst)
    measurable_const).inter ?_
  exact ((measurable_driftAdd (-a)).comp measurable_fst) Cone.measurableSet_isSublinear

/-- `Ω_good` is `θ`-invariant. -/
theorem envFlow_mem_goodSet {a : ℝ} {ω : envSpace d} (hω : ω ∈ goodSet d a) (s : ℝ) :
    envFlow s ω ∈ goodSet d a := by
  refine ⟨by simp, ?_⟩
  rw [envFlow_fst, ← pathShift_driftAdd]
  exact hω.2.pathShift s

/-- `Ω_good` has full `P₀`-measure. -/
theorem ae_goodSet (a : ℝ) (μG : Measure (DistRd d)) [IsProbabilityMeasure μG] :
    ∀ᵐ ω ∂(envLaw₀ d a μG), ω ∈ goodSet d a := by
  have hW : ∀ᵐ w ∂(wienerDriftLaw a), w 0 = 0 ∧ Cone.IsSublinear (driftAdd (-a) w) := by
    rw [wienerDriftLaw, ae_map_iff (measurable_driftAdd a).aemeasurable]
    · filter_upwards [isBMPath_id.zero, isBMPath_id.ae_sublinear] with B h0 hB
      refine ⟨by simpa using h0, ?_⟩
      rw [driftAdd_neg_driftAdd]
      exact (Cone.isSublinear_iff_tendsto B).2 (Sublinear.tendsto_cocompact hB)
    · exact (measurableSet_eq_fun (continuous_eval_const (0 : ℝ)).measurable measurable_const).inter
        ((measurable_driftAdd (-a)) Cone.measurableSet_isSublinear)
  have hmap : (envLaw₀ d a μG).map Prod.fst = wienerDriftLaw a := by
    rw [envLaw₀, Measure.map_fst_prod, measure_univ, one_smul]
  rw [← hmap] at hW
  exact ae_of_ae_map measurable_fst.aemeasurable hW

/-- On `Ω_good`, `|w(v) − a v| ≤ (a/2)|v| + C` for some `C ≥ 0`. -/
theorem exists_drift_bound {a : ℝ} (ha : 0 < a) {ω : envSpace d} (hω : ω ∈ goodSet d a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ, |ω.1 v - a * v| ≤ a / 2 * |v| + C := by
  obtain ⟨C, hC⟩ := hω.2 (a / 2) (by positivity)
  refine ⟨max C 0, le_max_right _ _, fun v => ?_⟩
  have := hC v
  simp only [driftAdd_apply] at this
  rw [show ω.1 v + -a * v = ω.1 v - a * v by ring] at this
  linarith [le_max_left C 0]

/-! ### `J`, `q` -/

/-- `J_t = ∫_{-∞}^t e^{ξ w(v)} dv`. -/
noncomputable def jInt (ξ : ℝ) (ω : envSpace d) (t : ℝ) : ℝ := ∫ v in Iic t, Real.exp (ξ * ω.1 v)

/-- `q(t) = e^{ξ w(t)} / J_t`. -/
noncomputable def qProc (ξ : ℝ) (ω : envSpace d) (t : ℝ) : ℝ := Real.exp (ξ * ω.1 t) / jInt ξ ω t

/-- `A_t = ∫_0^t e^{ξ w(v)} dv` (Lemma B1.4 (e)). -/
noncomputable def aInt (ξ : ℝ) (ω : envSpace d) (t : ℝ) : ℝ := ∫ v in (0 : ℝ)..t, Real.exp (ξ * ω.1 v)

theorem continuous_expPath (ξ : ℝ) (ω : envSpace d) : Continuous fun v => Real.exp (ξ * ω.1 v) := by fun_prop

section Good

variable {ξ a : ℝ} {ω : envSpace d}

/-- On `Ω_good` the integrand of `J` is integrable on `(-∞, t]`. -/
theorem integrableOn_expPath_Iic (hξ : 0 < ξ) (ha : 0 < a) (hω : ω ∈ goodSet d a) (t : ℝ) :
    IntegrableOn (fun v => Real.exp (ξ * ω.1 v)) (Iic t) := by
  obtain ⟨C, -, hC⟩ := exists_drift_bound ha hω
  have h0 : IntegrableOn (fun v => Real.exp (ξ * ω.1 v)) (Iic 0) := by
    have hg := (integrableOn_exp_mul_Iic (a := ξ * (a / 2)) (by positivity) 0).const_mul (Real.exp (ξ * C))
    refine hg.mono' (continuous_expPath ξ ω).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Iic).2 (ae_of_all _ fun v (hv : v ≤ 0) => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := hC v
    rw [abs_of_nonpos hv] at h1
    have h2 : ω.1 v ≤ a / 2 * v + C := by linarith [le_abs_self (ω.1 v - a * v)]
    nlinarith
  rcases le_or_gt t 0 with ht | ht
  · exact h0.mono_set (Iic_subset_Iic.2 ht)
  · have h1 : IntegrableOn (fun v => Real.exp (ξ * ω.1 v)) (Icc 0 t) :=
      (continuous_expPath ξ ω).continuousOn.integrableOn_Icc
    refine (h0.union h1).mono_set fun v (hv : v ≤ t) => ?_
    rcases le_or_gt v 0 with hv0 | hv0
    · exact Or.inl hv0
    · exact Or.inr ⟨hv0.le, hv⟩

theorem jInt_eq_add (hξ : 0 < ξ) (ha : 0 < a) (hω : ω ∈ goodSet d a) (s t : ℝ) :
    jInt ξ ω t = jInt ξ ω s + ∫ v in s..t, Real.exp (ξ * ω.1 v) := by
  rw [← intervalIntegral.integral_Iic_sub_Iic (integrableOn_expPath_Iic hξ ha hω s)
    (integrableOn_expPath_Iic hξ ha hω t), jInt, jInt]
  ring

/-- `J_t = J_0 + A_t`. -/
theorem jInt_eq_jInt_zero_add (hξ : 0 < ξ) (ha : 0 < a) (hω : ω ∈ goodSet d a) (t : ℝ) :
    jInt ξ ω t = jInt ξ ω 0 + aInt ξ ω t :=
  jInt_eq_add hξ ha hω 0 t

/-- **Lemma B1.4 (a)**: `0 < J_t`. -/
theorem jInt_pos (hξ : 0 < ξ) (ha : 0 < a) (hω : ω ∈ goodSet d a) (t : ℝ) : 0 < jInt ξ ω t := by
  rw [jInt, setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun v => (Real.exp_pos _).le)
    (integrableOn_expPath_Iic hξ ha hω t)]
  have hs : Function.support (fun v => Real.exp (ξ * ω.1 v)) = univ :=
    Function.support_eq_univ fun v => (Real.exp_pos _).ne'
  rw [hs, univ_inter, Real.volume_Iic]
  exact ENNReal.zero_lt_top

/-- **Lemma B1.4 (a)**: `J' = e^{ξ w}`. -/
theorem hasDerivAt_jInt (hξ : 0 < ξ) (ha : 0 < a) (hω : ω ∈ goodSet d a) (t : ℝ) :
    HasDerivAt (jInt ξ ω) (Real.exp (ξ * ω.1 t)) t := by
  have e : jInt ξ ω = fun s => jInt ξ ω 0 + ∫ v in (0 : ℝ)..s, Real.exp (ξ * ω.1 v) :=
    funext fun s => jInt_eq_add hξ ha hω 0 s
  rw [e]
  exact ((continuous_expPath ξ ω).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _

theorem continuous_jInt (hξ : 0 < ξ) (ha : 0 < a) (hω : ω ∈ goodSet d a) : Continuous (jInt ξ ω) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_jInt hξ ha hω t).continuousAt

/-- **Lemma B1.4 (a)**: `t ↦ J_t` is `C¹`. -/
theorem contDiff_jInt (hξ : 0 < ξ) (ha : 0 < a) (hω : ω ∈ goodSet d a) : ContDiff ℝ 1 (jInt ξ ω) := by
  refine contDiff_one_iff_deriv.2 ⟨fun t => (hasDerivAt_jInt hξ ha hω t).differentiableAt, ?_⟩
  have e : deriv (jInt ξ ω) = fun t => Real.exp (ξ * ω.1 t) := funext fun t => (hasDerivAt_jInt hξ ha hω t).deriv
  rw [e]
  exact continuous_expPath ξ ω

/-- **Lemma B1.4 (a)**: `J_t → 0` as `t → -∞`. -/
theorem tendsto_jInt_atBot (hξ : 0 < ξ) (ha : 0 < a) (hω : ω ∈ goodSet d a) :
    Tendsto (jInt ξ ω) atBot (𝓝 0) := by
  obtain ⟨C, -, hC⟩ := exists_drift_bound ha hω
  have hk : 0 < ξ * (a / 2) := by positivity
  -- the upper bound `J_t ≤ e^{ξC} e^{ξ a t/2} / (ξ a/2)` for `t ≤ 0`
  have hub : ∀ t ≤ 0, jInt ξ ω t ≤ Real.exp (ξ * C) * (Real.exp (ξ * (a / 2) * t) / (ξ * (a / 2))) := by
    intro t ht
    rw [← integral_exp_mul_Iic hk t, ← integral_const_mul, jInt]
    refine setIntegral_mono_on (integrableOn_expPath_Iic hξ ha hω t)
      ((integrableOn_exp_mul_Iic hk t).const_mul _) measurableSet_Iic fun v (hv : v ≤ t) => ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hv0 : v ≤ 0 := hv.trans ht
    have h1 := hC v
    rw [abs_of_nonpos hv0] at h1
    have h2 : ω.1 v ≤ a / 2 * v + C := by linarith [le_abs_self (ω.1 v - a * v)]
    nlinarith
  have hlim : Tendsto (fun t => Real.exp (ξ * C) * (Real.exp (ξ * (a / 2) * t) / (ξ * (a / 2)))) atBot (𝓝 0) := by
    have h1 : Tendsto (fun t => Real.exp (ξ * (a / 2) * t)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hk)
    simpa using (h1.div_const (ξ * (a / 2))).const_mul (Real.exp (ξ * C))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun t => (jInt_pos hξ ha hω t).le
  · filter_upwards [eventually_le_atBot 0] with t ht using hub t ht

/-- **Lemma B1.4 (a)**: `J_t → ∞` as `t → ∞`. -/
theorem tendsto_jInt_atTop (hξ : 0 < ξ) (ha : 0 < a) (hω : ω ∈ goodSet d a) :
    Tendsto (jInt ξ ω) atTop atTop := by
  obtain ⟨C, hC0, hC⟩ := exists_drift_bound ha hω
  have hlb : ∀ t ≥ 0, Real.exp (-(ξ * C)) * t ≤ jInt ξ ω t := by
    intro t ht
    rw [jInt_eq_add hξ ha hω 0 t]
    have h1 : Real.exp (-(ξ * C)) * t = ∫ v in (0 : ℝ)..t, Real.exp (-(ξ * C)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
    have h2 : ∫ v in (0 : ℝ)..t, Real.exp (-(ξ * C)) ≤ ∫ v in (0 : ℝ)..t, Real.exp (ξ * ω.1 v) := by
      refine intervalIntegral.integral_mono_on ht intervalIntegrable_const
        ((continuous_expPath ξ ω).intervalIntegrable _ _) fun v hv => Real.exp_le_exp.2 ?_
      have h3 := hC v
      rw [abs_of_nonneg hv.1] at h3
      have h4 : a * v - ω.1 v ≤ a / 2 * v + C := by linarith [neg_abs_le (ω.1 v - a * v)]
      have h5 : 0 ≤ a / 2 * v := mul_nonneg (by linarith) hv.1
      have h6 : -C ≤ ω.1 v := by linarith
      have h7 := mul_le_mul_of_nonneg_left h6 hξ.le
      linarith
    linarith [jInt_pos hξ ha hω 0]
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop (Real.exp_pos (-(ξ * C))))
  filter_upwards [eventually_ge_atTop 0] with t ht using hlb t ht

theorem qProc_pos (hξ : 0 < ξ) (ha : 0 < a) (hω : ω ∈ goodSet d a) (t : ℝ) : 0 < qProc ξ ω t :=
  div_pos (Real.exp_pos _) (jInt_pos hξ ha hω t)

theorem continuous_qProc (hξ : 0 < ξ) (ha : 0 < a) (hω : ω ∈ goodSet d a) : Continuous (qProc ξ ω) :=
  (continuous_expPath ξ ω).div (continuous_jInt hξ ha hω) fun t => (jInt_pos hξ ha hω t).ne'

/-- `q(0) J_0 = 1` on `Ω_good` (`w(0) = 0`). -/
theorem qProc_zero_mul_jInt (hξ : 0 < ξ) (ha : 0 < a) (hω : ω ∈ goodSet d a) :
    qProc ξ ω 0 * jInt ξ ω 0 = 1 := by
  rw [qProc, hω.1, mul_zero, Real.exp_zero, one_div, inv_mul_cancel₀ (jInt_pos hξ ha hω 0).ne']

theorem qProc_zero_eq (hω : ω ∈ goodSet d a) : qProc ξ ω 0 = 1 / jInt ξ ω 0 := by
  rw [qProc, hω.1, mul_zero, Real.exp_zero]

end Good

/-! ### `u`, `t`, `Y` -/

open Classical in
/-- `u(t) = ξ⁻¹ log(J_t/J_0)` on `Ω_good`, `u(t) = t` elsewhere. -/
noncomputable def uClock (ξ a : ℝ) (ω : envSpace d) (t : ℝ) : ℝ :=
  if ω ∈ goodSet d a then ξ⁻¹ * Real.log (jInt ξ ω t / jInt ξ ω 0) else t

/-- `t(u) = inf {t : u ≤ u(t)}`, the inverse of `u` (`tClock_eq_symm`). -/
noncomputable def tClock (ξ a : ℝ) (ω : envSpace d) (u : ℝ) : ℝ := sInf {t | u ≤ uClock ξ a ω t}

/-- `Y_u = q(t(u))/ξ²`. -/
noncomputable def yProc (ξ a : ℝ) (ω : envSpace d) (u : ℝ) : ℝ := qProc ξ ω (tClock ξ a ω u) / ξ ^ 2

section Clock

variable {ξ a : ℝ} {ω : envSpace d}

theorem uClock_of_mem (hω : ω ∈ goodSet d a) (t : ℝ) :
    uClock ξ a ω t = ξ⁻¹ * Real.log (jInt ξ ω t / jInt ξ ω 0) := by
  simp [uClock, hω]

theorem uClock_of_not_mem (hω : ω ∉ goodSet d a) (t : ℝ) : uClock ξ a ω t = t := by
  simp [uClock, hω]

/-- `u(0) = 0` (for every `ω`). -/
@[simp] theorem uClock_zero (ξ a : ℝ) (ω : envSpace d) : uClock ξ a ω 0 = 0 := by
  by_cases hω : ω ∈ goodSet d a
  · rw [uClock_of_mem hω]
    rcases eq_or_ne (jInt ξ ω 0) 0 with h | h
    · simp [h]
    · simp [div_self h]
  · exact uClock_of_not_mem hω 0

/-- **Lemma B1.4 (b)**: `u' = q/ξ` on `Ω_good`. -/
theorem hasDerivAt_uClock (hξ : 0 < ξ) (ha : 0 < a) (hω : ω ∈ goodSet d a) (t : ℝ) :
    HasDerivAt (uClock ξ a ω) (qProc ξ ω t / ξ) t := by
  have e : uClock ξ a ω = fun s => ξ⁻¹ * Real.log (jInt ξ ω s / jInt ξ ω 0) := funext (uClock_of_mem hω)
  rw [e]
  have hJ0 := jInt_pos hξ ha hω 0
  have h1 : HasDerivAt (fun s => jInt ξ ω s / jInt ξ ω 0) (Real.exp (ξ * ω.1 t) / jInt ξ ω 0) t :=
    (hasDerivAt_jInt hξ ha hω t).div_const _
  have h2 := (h1.log (div_pos (jInt_pos hξ ha hω t) hJ0).ne').const_mul ξ⁻¹
  refine h2.congr_deriv ?_
  simp only [qProc]
  field_simp

theorem strictMono_uClock (hξ : 0 < ξ) (ha : 0 < a) (ω : envSpace d) : StrictMono (uClock ξ a ω) := by
  by_cases hω : ω ∈ goodSet d a
  · refine strictMono_of_deriv_pos fun t => ?_
    rw [(hasDerivAt_uClock hξ ha hω t).deriv]
    exact div_pos (qProc_pos hξ ha hω t) hξ
  · have e : uClock ξ a ω = id := funext (uClock_of_not_mem hω)
    rw [e]
    exact strictMono_id

theorem continuous_uClock (hξ : 0 < ξ) (ha : 0 < a) (ω : envSpace d) : Continuous (uClock ξ a ω) := by
  by_cases hω : ω ∈ goodSet d a
  · exact continuous_iff_continuousAt.2 fun t => (hasDerivAt_uClock hξ ha hω t).continuousAt
  · have e : uClock ξ a ω = id := funext (uClock_of_not_mem hω)
    rw [e]
    exact continuous_id

theorem tendsto_uClock_atTop (hξ : 0 < ξ) (ha : 0 < a) (ω : envSpace d) :
    Tendsto (uClock ξ a ω) atTop atTop := by
  by_cases hω : ω ∈ goodSet d a
  · have e : uClock ξ a ω = fun s => ξ⁻¹ * Real.log (jInt ξ ω s / jInt ξ ω 0) := funext (uClock_of_mem hω)
    rw [e]
    refine Tendsto.const_mul_atTop (inv_pos.2 hξ) (Real.tendsto_log_atTop.comp ?_)
    exact (tendsto_jInt_atTop hξ ha hω).atTop_div_const (jInt_pos hξ ha hω 0)
  · have e : uClock ξ a ω = id := funext (uClock_of_not_mem hω)
    rw [e]
    exact tendsto_id

theorem tendsto_uClock_atBot (hξ : 0 < ξ) (ha : 0 < a) (ω : envSpace d) :
    Tendsto (uClock ξ a ω) atBot atBot := by
  by_cases hω : ω ∈ goodSet d a
  · have e : uClock ξ a ω = fun s => ξ⁻¹ * Real.log (jInt ξ ω s / jInt ξ ω 0) := funext (uClock_of_mem hω)
    rw [e]
    refine Tendsto.const_mul_atBot (inv_pos.2 hξ) (Real.tendsto_log_nhdsGT_zero.comp ?_)
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => ?_⟩
    · simpa using (tendsto_jInt_atBot hξ ha hω).div_const (jInt ξ ω 0)
    · exact div_pos (jInt_pos hξ ha hω t) (jInt_pos hξ ha hω 0)
  · have e : uClock ξ a ω = id := funext (uClock_of_not_mem hω)
    rw [e]
    exact tendsto_id

/-- **Lemma B1.4 (b)**: `u` is an increasing bijection of `ℝ` (for every `ω`; the identity off `Ω_good`). -/
noncomputable def uIso (hξ : 0 < ξ) (ha : 0 < a) (ω : envSpace d) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (uClock ξ a ω) (strictMono_uClock hξ ha ω)
    ((continuous_uClock hξ ha ω).surjective (tendsto_uClock_atTop hξ ha ω) (tendsto_uClock_atBot hξ ha ω))

@[simp] theorem coe_uIso (hξ : 0 < ξ) (ha : 0 < a) (ω : envSpace d) : ⇑(uIso hξ ha ω) = uClock ξ a ω := rfl

/-- `t = u⁻¹`. -/
theorem tClock_eq_symm (hξ : 0 < ξ) (ha : 0 < a) (ω : envSpace d) (u : ℝ) :
    tClock ξ a ω u = (uIso hξ ha ω).symm u := by
  have e : {t | u ≤ uClock ξ a ω t} = Ici ((uIso hξ ha ω).symm u) := by
    ext t
    simp only [mem_ofPred_eq, mem_Ici, OrderIso.symm_apply_le, coe_uIso]
  rw [tClock, e, csInf_Ici]

theorem uClock_tClock (hξ : 0 < ξ) (ha : 0 < a) (ω : envSpace d) (u : ℝ) :
    uClock ξ a ω (tClock ξ a ω u) = u := by
  rw [tClock_eq_symm hξ ha, ← coe_uIso hξ ha, OrderIso.apply_symm_apply]

theorem tClock_uClock (hξ : 0 < ξ) (ha : 0 < a) (ω : envSpace d) (t : ℝ) :
    tClock ξ a ω (uClock ξ a ω t) = t := by
  rw [tClock_eq_symm hξ ha, ← coe_uIso hξ ha, OrderIso.symm_apply_apply]

theorem tClock_le_iff (hξ : 0 < ξ) (ha : 0 < a) (ω : envSpace d) {u t : ℝ} :
    tClock ξ a ω u ≤ t ↔ u ≤ uClock ξ a ω t := by
  rw [tClock_eq_symm hξ ha, OrderIso.symm_apply_le, coe_uIso]

theorem le_tClock_iff (hξ : 0 < ξ) (ha : 0 < a) (ω : envSpace d) {u t : ℝ} :
    t ≤ tClock ξ a ω u ↔ uClock ξ a ω t ≤ u := by
  rw [tClock_eq_symm hξ ha, OrderIso.le_symm_apply, coe_uIso]

@[simp] theorem tClock_zero (hξ : 0 < ξ) (ha : 0 < a) (ω : envSpace d) : tClock ξ a ω 0 = 0 := by
  have h := tClock_uClock hξ ha ω 0
  rwa [uClock_zero] at h

theorem strictMono_tClock (hξ : 0 < ξ) (ha : 0 < a) (ω : envSpace d) : StrictMono (tClock ξ a ω) := by
  have e : tClock ξ a ω = (uIso hξ ha ω).symm := funext (tClock_eq_symm hξ ha ω)
  rw [e]
  exact (uIso hξ ha ω).symm.strictMono

theorem continuous_tClock (hξ : 0 < ξ) (ha : 0 < a) (ω : envSpace d) : Continuous (tClock ξ a ω) := by
  have e : tClock ξ a ω = (uIso hξ ha ω).symm := funext (tClock_eq_symm hξ ha ω)
  rw [e]
  exact (uIso hξ ha ω).symm.continuous

theorem tClock_of_not_mem (hξ : 0 < ξ) (ha : 0 < a) (hω : ω ∉ goodSet d a) (u : ℝ) : tClock ξ a ω u = u := by
  have h := tClock_uClock hξ ha ω u
  rwa [uClock_of_not_mem hω u] at h

/-- **Lemma B1.4 (b)**: `t'(u) = 1/(ξ Y_u)` on `Ω_good`. -/
theorem hasDerivAt_tClock (hξ : 0 < ξ) (ha : 0 < a) (hω : ω ∈ goodSet d a) (u : ℝ) :
    HasDerivAt (tClock ξ a ω) (1 / (ξ * yProc ξ a ω u)) u := by
  have hq := qProc_pos hξ ha hω (tClock ξ a ω u)
  have h := (hasDerivAt_uClock hξ ha hω (tClock ξ a ω u)).of_local_left_inverse
    (continuous_tClock hξ ha ω).continuousAt (div_pos hq hξ).ne'
    (Eventually.of_forall fun y => uClock_tClock hξ ha ω y)
  refine h.congr_deriv ?_
  simp only [yProc]
  field_simp

theorem yProc_pos (hξ : 0 < ξ) (ha : 0 < a) (hω : ω ∈ goodSet d a) (u : ℝ) : 0 < yProc ξ a ω u :=
  div_pos (qProc_pos hξ ha hω _) (by positivity)

/-- **Lemma B1.4 (b)**: `u` is `C¹`. -/
theorem contDiff_uClock (hξ : 0 < ξ) (ha : 0 < a) (hω : ω ∈ goodSet d a) : ContDiff ℝ 1 (uClock ξ a ω) := by
  refine contDiff_one_iff_deriv.2 ⟨fun t => (hasDerivAt_uClock hξ ha hω t).differentiableAt, ?_⟩
  have e : deriv (uClock ξ a ω) = fun t => qProc ξ ω t / ξ := funext fun t => (hasDerivAt_uClock hξ ha hω t).deriv
  rw [e]
  exact (continuous_qProc hξ ha hω).div_const ξ

theorem continuous_yProc (hξ : 0 < ξ) (ha : 0 < a) (hω : ω ∈ goodSet d a) : Continuous (yProc ξ a ω) :=
  ((continuous_qProc hξ ha hω).comp (continuous_tClock hξ ha ω)).div_const _

/-- **Lemma B1.4 (b)**: `t(·)` is `C¹`. -/
theorem contDiff_tClock (hξ : 0 < ξ) (ha : 0 < a) (hω : ω ∈ goodSet d a) : ContDiff ℝ 1 (tClock ξ a ω) := by
  refine contDiff_one_iff_deriv.2 ⟨fun u => (hasDerivAt_tClock hξ ha hω u).differentiableAt, ?_⟩
  have e : deriv (tClock ξ a ω) = fun u => 1 / (ξ * yProc ξ a ω u) :=
    funext fun u => (hasDerivAt_tClock hξ ha hω u).deriv
  rw [e]
  exact continuous_const.div (continuous_const.mul (continuous_yProc hξ ha hω)) fun u =>
    (mul_pos hξ (yProc_pos hξ ha hω u)).ne'

end Clock

end ConformalDimension.Radial
