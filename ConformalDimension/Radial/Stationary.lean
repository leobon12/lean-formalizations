import ConformalDimension.Radial.Palm
import ConformalDimension.Radial.PastMoments

/-!
# The stationary law `P_*` (blueprint B, Lemmas B2.2, B2.3, B2.4 and the remark-form of (7.1))

* `palmLaw d a ξ μG = P_* = (q(0)/E₀ q(0)) · P₀`;
* **Lemma B2.2**: `isFlowOn_envFlow`, `isPalmClock_clockDensity` (the hypotheses of the abstract Palm identity hold for
  `v = q(0)/ξ` on `Ω_good`), `palmClock_eq_uClock` (`U = u`), `palmInv_eq_tClock` (`T = t`), `palmShift_eq_uShift`
  (`Ψ_u = θ_{t(u)}`), `integrable_qProc_zero`, `integral_qProc_zero_pos` (`E₀ q(0) ∈ (0, ∞)`),
  `isProbabilityMeasure_palmLaw`, `map_uShift_palmLaw` (`P_*` is invariant under `Ψ_u = θ_{t(u)}` for every `u`);
* the remark-form of (7.1): `lintegral_indicator_jInt_le`: `E₀[1{J_0 ≤ T} Φ] ≤ E₀ q(0) · T · E_* Φ` for `Φ ≥ 0`;
* **Lemma B2.3**: (a) `map_fwd_past_palmLaw` (under `P_*` the forward path has law `driftBMLaw a 0` and is independent of
  `𝔉₀`), `measurable_yProc_zero_pastSigma` (`Y₀` is `𝔉₀`-measurable); (b) `lintegral_uShift_fwd`
  (`E_*[(X · F(Y₀, w⁺)) ∘ Ψ_{u₀}] = E_*[X · f(Y₀)]`, `f(y) = E F(y, V)`, `V ~ driftBMLaw a 0`, `X` `𝔉₀`-measurable);
* **Lemma B2.4**: `lintegral_yProc_zero_rpow_palmLaw_lt_top`: `E_* Y₀^κ < ∞` for every `κ > −1 − 2a/ξ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace ConformalDimension.Radial

open HigherDimLQGMetric GMCTilings

variable {d : ℕ}

/-- `(μ.withDensity (f ∘ g)).map g = (μ.map g).withDensity f`. -/
theorem map_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) {g : α → β}
    (hg : Measurable g) {f : β → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity (f ∘ g)).map g = (μ.map g).withDensity f := by
  ext s hs
  rw [Measure.map_apply hg hs, withDensity_apply _ (hg hs), withDensity_apply _ hs, setLIntegral_map hs hf hg]
  rfl

/-- The clock density `v = q(0)/ξ` of Lemma B2.2. -/
noncomputable def clockDensity (ξ : ℝ) (ω : envSpace d) : ℝ := qProc ξ ω 0 / ξ

/-- The stationary law `P_* = (q(0)/E₀ q(0)) · P₀`. -/
noncomputable def palmLaw (d : ℕ) (a ξ : ℝ) (μG : Measure (DistRd d)) : Measure (envSpace d) :=
  (envLaw₀ d a μG).withDensity fun ω => ENNReal.ofReal (qProc ξ ω 0 / ∫ ω', qProc ξ ω' 0 ∂(envLaw₀ d a μG))

theorem jInt_nonneg (ξ : ℝ) (ω : envSpace d) (t : ℝ) : 0 ≤ jInt ξ ω t :=
  setIntegral_nonneg measurableSet_Iic fun _ _ => (Real.exp_pos _).le

theorem qProc_nonneg (ξ : ℝ) (ω : envSpace d) (t : ℝ) : 0 ≤ qProc ξ ω t :=
  div_nonneg (Real.exp_pos _).le (jInt_nonneg ξ ω t)

section Hyp

variable {a ξ : ℝ} {μG : Measure (DistRd d)}

/-! ### Lemma B2.2 -/

/-- `θ` is a measurable flow on `Ω_good`. -/
theorem isFlowOn_envFlow (a : ℝ) : IsFlowOn (envFlow (d := d)) (goodSet d a) where
  measurable := measurable_envFlow
  measurableSet := measurableSet_goodSet a
  mapsTo s _ hω := envFlow_mem_goodSet hω s
  zero _ hω := envFlow_zero hω.1
  add s t ω _ := envFlow_add s t ω

/-- `U = u` on `Ω_good` (Lemma B2.2). -/
theorem palmClock_eq_uClock (hξ : 0 < ξ) (ha : 0 < a) {ω : envSpace d} (hω : ω ∈ goodSet d a) (t : ℝ) :
    palmClock envFlow (clockDensity ξ) ω t = uClock ξ a ω t := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (f := uClock ξ a ω)
    (f' := fun s => qProc ξ ω s / ξ) (fun s _ => hasDerivAt_uClock hξ ha hω s)
    (((continuous_qProc hξ ha hω).div_const ξ).intervalIntegrable _ _)
  rw [uClock_zero, sub_zero] at h
  rw [palmClock, ← h]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [clockDensity, qProc_envFlow, add_zero]

/-- The hypotheses of the abstract Palm identity for `v = q(0)/ξ` (Lemma B2.2). -/
theorem isPalmClock_clockDensity (hξ : 0 < ξ) (ha : 0 < a) :
    IsPalmClock (envFlow (d := d)) (goodSet d a) (clockDensity ξ) where
  measurable := (measurable_qProc ξ 0).div_const ξ
  pos ω hω s := by
    simp only [clockDensity, qProc_envFlow, add_zero]
    exact div_pos (qProc_pos hξ ha hω s) hξ
  continuous ω hω := by
    simp only [clockDensity, qProc_envFlow, add_zero]
    exact (continuous_qProc hξ ha hω).div_const ξ
  tendsto_atTop ω hω := by
    have e : (fun t => ∫ s in (0 : ℝ)..t, clockDensity ξ (envFlow s ω)) = uClock ξ a ω :=
      funext fun t => palmClock_eq_uClock hξ ha hω t
    rw [e]
    exact tendsto_uClock_atTop hξ ha ω
  tendsto_atBot ω hω := by
    have e : (fun t => ∫ s in (0 : ℝ)..t, clockDensity ξ (envFlow s ω)) = uClock ξ a ω :=
      funext fun t => palmClock_eq_uClock hξ ha hω t
    rw [e]
    exact tendsto_uClock_atBot hξ ha ω

/-- `T = t` on `Ω_good`. -/
theorem palmInv_eq_tClock (hξ : 0 < ξ) (ha : 0 < a) {ω : envSpace d} (hω : ω ∈ goodSet d a) (u : ℝ) :
    palmInv envFlow (clockDensity ξ) (goodSet d a) ω u = tClock ξ a ω u := by
  have e : palmClock envFlow (clockDensity ξ) ω = uClock ξ a ω := funext (palmClock_eq_uClock hξ ha hω)
  simp only [palmInv, hω, ↓reduceIte, e, tClock]

/-- `Ψ_u = θ_{t(u)}` on `Ω_good`. -/
theorem palmShift_eq_uShift (hξ : 0 < ξ) (ha : 0 < a) {ω : envSpace d} (hω : ω ∈ goodSet d a) (u : ℝ) :
    palmShift envFlow (clockDensity ξ) (goodSet d a) u ω = uShift ξ a u ω := by
  rw [palmShift_of_mem hω, palmInv_eq_tClock hξ ha hω, uShift]

variable [IsProbabilityMeasure μG]

/-- `E₀ q(0) < ∞` (Lemma B2.2). -/
theorem integrable_qProc_zero (hξ : 0 < ξ) (ha : 0 < a) :
    Integrable (fun ω => qProc ξ ω 0) (envLaw₀ d a μG) := by
  refine ⟨(measurable_qProc ξ 0).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => qProc_nonneg ξ ω 0)]
  have h := lintegral_qProc_zero_rpow_lt_top hξ ha μG zero_le_one
  simpa only [Real.rpow_one] using h

/-- `E₀ q(0) > 0` (Lemma B2.2). -/
theorem integral_qProc_zero_pos (hξ : 0 < ξ) (ha : 0 < a) : 0 < ∫ ω, qProc ξ ω 0 ∂(envLaw₀ d a μG) := by
  rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun ω => qProc_nonneg ξ ω 0)
    (integrable_qProc_zero hξ ha)]
  have hsupp : goodSet d a ⊆ Function.support fun ω => qProc ξ ω 0 := fun ω hω =>
    (qProc_pos hξ ha hω 0).ne'
  have h1 : envLaw₀ d a μG (goodSet d a) = 1 := by
    rw [← prob_compl_eq_zero_iff (measurableSet_goodSet a)]
    exact ae_iff.1 (ae_goodSet a μG)
  calc (0 : ℝ≥0∞) < 1 := zero_lt_one
    _ = envLaw₀ d a μG (goodSet d a) := h1.symm
    _ ≤ envLaw₀ d a μG _ := measure_mono hsupp

theorem integrable_clockDensity (hξ : 0 < ξ) (ha : 0 < a) :
    Integrable (clockDensity ξ) (envLaw₀ d a μG) :=
  (integrable_qProc_zero hξ ha).div_const ξ

omit [IsProbabilityMeasure μG] in
/-- The abstract Palm measure of `v = q(0)/ξ` is `P_*`. -/
theorem palmMeasure_clockDensity (hξ : 0 < ξ) :
    palmMeasure (envLaw₀ d a μG) (clockDensity ξ) = palmLaw d a ξ μG := by
  rw [palmMeasure, palmLaw]
  congr 1
  funext ω
  have hint : ∫ ω', clockDensity ξ ω' ∂(envLaw₀ d a μG) = (∫ ω', qProc ξ ω' 0 ∂(envLaw₀ d a μG)) / ξ := by
    simp only [clockDensity]
    exact integral_div ξ _
  rw [hint, clockDensity, div_div_div_cancel_right₀ hξ.ne']

/-- **Lemma B2.2**: `P_*` is a probability measure. -/
theorem isProbabilityMeasure_palmLaw (hξ : 0 < ξ) (ha : 0 < a) : IsProbabilityMeasure (palmLaw d a ξ μG) := by
  rw [← palmMeasure_clockDensity hξ]
  exact isProbabilityMeasure_palmMeasure (isFlowOn_envFlow a) (isPalmClock_clockDensity hξ ha) (ae_goodSet a μG)
    (integrable_clockDensity hξ ha)

omit [IsProbabilityMeasure μG] in
theorem palmLaw_absolutelyContinuous : palmLaw d a ξ μG ≪ envLaw₀ d a μG :=
  withDensity_absolutelyContinuous _ _

theorem ae_goodSet_palmLaw : ∀ᵐ ω ∂(palmLaw d a ξ μG), ω ∈ goodSet d a :=
  palmLaw_absolutelyContinuous (ae_goodSet a μG)

/-- **Lemma B2.2**: `P_*` is invariant under `Ψ_u = θ_{t(u)}` for every `u ∈ ℝ`. -/
theorem map_uShift_palmLaw (hξ : 0 < ξ) (ha : 0 < a) (hG : IsDilationInvariant μG) (u : ℝ) :
    (palmLaw d a ξ μG).map (uShift ξ a u) = palmLaw d a ξ μG := by
  have h := map_palmShift_palmMeasure (isFlowOn_envFlow a) (isPalmClock_clockDensity hξ ha) (ae_goodSet a μG)
    (fun s => measurePreserving_envFlow hG s) (integrable_clockDensity hξ ha) u
  rw [palmMeasure_clockDensity hξ] at h
  have hae : palmShift envFlow (clockDensity ξ) (goodSet d a) u =ᵐ[palmLaw d a ξ μG] uShift ξ a u := by
    filter_upwards [ae_goodSet_palmLaw] with ω hω
    exact palmShift_eq_uShift hξ ha hω u
  rw [← Measure.map_congr hae, h]

theorem measurePreserving_uShift (hξ : 0 < ξ) (ha : 0 < a) (hG : IsDilationInvariant μG) (u : ℝ) :
    MeasurePreserving (uShift ξ a u) (palmLaw d a ξ μG) (palmLaw d a ξ μG) :=
  ⟨measurable_uShift hξ ha u, map_uShift_palmLaw hξ ha hG u⟩

omit [IsProbabilityMeasure μG] in
/-- `∫⁻ Φ dP_* = ∫⁻ (q(0)/E₀ q(0)) Φ dP₀`. -/
theorem lintegral_palmLaw {Φ : envSpace d → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ ω ∂(palmLaw d a ξ μG) =
      ∫⁻ ω, ENNReal.ofReal (qProc ξ ω 0 / ∫ ω', qProc ξ ω' 0 ∂(envLaw₀ d a μG)) * Φ ω ∂(envLaw₀ d a μG) := by
  rw [palmLaw, lintegral_withDensity_eq_lintegral_mul (μ := envLaw₀ d a μG)
    (f := fun ω => ENNReal.ofReal (qProc ξ ω 0 / ∫ ω', qProc ξ ω' 0 ∂(envLaw₀ d a μG)))
    (ENNReal.measurable_ofReal.comp ((measurable_qProc ξ 0).div_const _)) hΦ]
  rfl

/-! ### The remark-form of (7.1) -/

/-- **(7.1), remark form** (blueprint Lemma B2.2, Remark): `E₀[1{J_0 ≤ T} Φ] ≤ E₀ q(0) · T · E_* Φ` for measurable
`Φ ≥ 0` (the paper's constant `ξa = E₀ q(0)` is never needed). -/
theorem lintegral_indicator_jInt_le (hξ : 0 < ξ) (ha : 0 < a) (T : ℝ) {Φ : envSpace d → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    ∫⁻ ω, {ω | jInt ξ ω 0 ≤ T}.indicator Φ ω ∂(envLaw₀ d a μG) ≤
      ENNReal.ofReal (∫ ω, qProc ξ ω 0 ∂(envLaw₀ d a μG)) * ENNReal.ofReal T *
        ∫⁻ ω, Φ ω ∂(palmLaw d a ξ μG) := by
  set c := ∫ ω, qProc ξ ω 0 ∂(envLaw₀ d a μG)
  have hc := integral_qProc_zero_pos (μG := μG) hξ ha
  rw [lintegral_palmLaw hΦ, ← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_goodSet a μG] with ω hω
  by_cases hT : jInt ξ ω 0 ≤ T
  · rw [Set.indicator_of_mem (show ω ∈ {ω | jInt ξ ω 0 ≤ T} from hT), ← mul_assoc]
    refine le_mul_of_one_le_left (show (0 : ℝ≥0∞) ≤ Φ ω by positivity) ?_
    have hq := qProc_zero_mul_jInt hξ ha hω
    have hJ := jInt_pos hξ ha hω 0
    have hT0 : 0 < T := lt_of_lt_of_le hJ hT
    rw [← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hqT : 1 ≤ qProc ξ ω 0 * T := by
      rw [← hq]
      exact mul_le_mul_of_nonneg_left hT (qProc_nonneg ξ ω 0)
    have hc' : c ≠ 0 := hc.ne'
    calc (1 : ℝ) ≤ qProc ξ ω 0 * T := hqT
      _ = c * T * (qProc ξ ω 0 / c) := by field_simp
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | jInt ξ ω 0 ≤ T} from hT)]
    positivity

/-! ### Lemma B2.3 -/

theorem measurable_pastQ (ξ : ℝ) : Measurable fun η : envSpace d => qProc ξ η 0 := measurable_qProc ξ 0

/-- `Y₀` is `𝔉₀`-measurable (Lemma B2.3 (a)). -/
theorem measurable_yProc_zero_pastSigma (hξ : 0 < ξ) (ha : 0 < a) :
    Measurable[pastSigma d] fun ω : envSpace d => yProc ξ a ω 0 := by
  have e : (fun ω : envSpace d => yProc ξ a ω 0) = (fun η => qProc ξ η 0 / ξ ^ 2) ∘ pastMap := by
    funext ω
    exact yProc_zero_eq_pastMap hξ ha ω
  rw [e]
  exact ((measurable_qProc ξ 0).div_const _).comp (comap_measurable _)

omit [IsProbabilityMeasure μG] in
/-- `P_*` has the `𝔉₀`-measurable density `q(0)/E₀ q(0)`: `P_* = P₀.withDensity (D ∘ pastMap)`. -/
theorem palmLaw_eq_withDensity_past :
    palmLaw d a ξ μG = (envLaw₀ d a μG).withDensity
      ((fun η => ENNReal.ofReal (qProc ξ η 0 / ∫ ω', qProc ξ ω' 0 ∂(envLaw₀ d a μG))) ∘ pastMap) := by
  rw [palmLaw]
  congr 1
  funext ω
  simp only [Function.comp_apply, qProc_pastMap]

/-- **Lemma B2.3 (a)**: under `P_*` the forward path `w|_{[0,∞)}` has the law `driftBMLaw a 0` (Brownian motion with
drift `a` from `0`) and is independent of `𝔉₀`. -/
theorem map_fwd_past_palmLaw (ξ : ℝ) :
    (palmLaw d a ξ μG).map (fun ω => (fwdPath ω.1, pastMap ω)) =
      (LBMHigherDim.driftBMLaw a 0).prod ((palmLaw d a ξ μG).map pastMap) := by
  set D : envSpace d → ℝ≥0∞ := fun η => ENNReal.ofReal (qProc ξ η 0 / ∫ ω', qProc ξ ω' 0 ∂(envLaw₀ d a μG))
  have hD : Measurable D := ENNReal.measurable_ofReal.comp ((measurable_qProc ξ 0).div_const _)
  have hΞ : Measurable fun ω : envSpace d => (fwdPath ω.1, pastMap ω) :=
    (measurable_fwdPath.comp measurable_fst).prodMk measurable_pastMap
  have h1 : (D ∘ pastMap) = (D ∘ Prod.snd) ∘ fun ω : envSpace d => (fwdPath ω.1, pastMap ω) := rfl
  rw [palmLaw_eq_withDensity_past, h1, map_withDensity_comp _ hΞ (hD.comp measurable_snd),
    map_fwd_past_envLaw₀, ← h1, map_withDensity_comp _ measurable_pastMap hD,
    prod_withDensity_right hD]
  rfl

/-- **Lemma B2.3 (a)**, independence form. -/
theorem indepFun_fwd_past_palmLaw (hξ : 0 < ξ) (ha : 0 < a) :
    IndepFun (fun ω : envSpace d => fwdPath ω.1) pastMap (palmLaw d a ξ μG) := by
  have := isProbabilityMeasure_palmLaw (μG := μG) hξ ha
  have hmarg : (palmLaw d a ξ μG).map (fun ω => fwdPath ω.1) = LBMHigherDim.driftBMLaw a 0 := by
    have h := congrArg (Measure.map Prod.fst) (map_fwd_past_palmLaw (μG := μG) (a := a) ξ)
    have hΞ : Measurable fun ω : envSpace d => (fwdPath ω.1, pastMap ω) :=
      (measurable_fwdPath.comp measurable_fst).prodMk measurable_pastMap
    rw [Measure.map_map measurable_fst hΞ, Measure.map_fst_prod, measure_univ, one_smul] at h
    exact h
  refine (indepFun_iff_map_prod_eq_prod_map_map (f := fun ω : envSpace d => fwdPath ω.1) (g := pastMap)
    (measurable_fwdPath.comp measurable_fst).aemeasurable measurable_pastMap.aemeasurable).2 ?_
  rw [map_fwd_past_palmLaw, hmarg]

/-- **Lemma B2.3 (b)**: for every `u₀`, `𝔉₀`-measurable `X = X' ∘ pastMap ≥ 0` and measurable `F ≥ 0` on
`ℝ × C([0,∞), ℝ)`: `E_*[(X · F(Y₀, w⁺)) ∘ Ψ_{u₀}] = E_*[X · f(Y₀)]` with `f(y) = E F(y, V)`, `V ~ driftBMLaw a 0`. -/
theorem lintegral_uShift_fwd (hξ : 0 < ξ) (ha : 0 < a) (hG : IsDilationInvariant μG) (u₀ : ℝ)
    {X : envSpace d → ℝ≥0∞} (hX : Measurable X) {F : ℝ × C(ℝ≥0, ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, X (pastMap (uShift ξ a u₀ ω)) *
        F (yProc ξ a (uShift ξ a u₀ ω) 0, fwdPath (uShift ξ a u₀ ω).1) ∂(palmLaw d a ξ μG) =
      ∫⁻ ω, X (pastMap ω) * ∫⁻ V, F (yProc ξ a ω 0, V) ∂(LBMHigherDim.driftBMLaw a 0) ∂(palmLaw d a ξ μG) := by
  set Ŷ : envSpace d → ℝ := fun η => qProc ξ η 0 / ξ ^ 2
  have hŶ : Measurable Ŷ := (measurable_qProc ξ 0).div_const _
  set H : C(ℝ≥0, ℝ) × envSpace d → ℝ≥0∞ := fun p => X p.2 * F (Ŷ p.2, p.1)
  have hH : Measurable H := (hX.comp measurable_snd).mul (hF.comp ((hŶ.comp measurable_snd).prodMk measurable_fst))
  have hΞ : Measurable fun ω : envSpace d => (fwdPath ω.1, pastMap ω) :=
    (measurable_fwdPath.comp measurable_fst).prodMk measurable_pastMap
  have hint : ∀ ω : envSpace d, X (pastMap ω) * F (yProc ξ a ω 0, fwdPath ω.1) =
      H (fwdPath ω.1, pastMap ω) := fun ω => by
    simp only [H, Ŷ, yProc_zero_eq_pastMap hξ ha ω]
  have hm : Measurable fun ω : envSpace d => H (fwdPath ω.1, pastMap ω) := hH.comp hΞ
  have := isProbabilityMeasure_palmLaw (μG := μG) hξ ha
  -- invariance under `Ψ_{u₀}`
  have h1 : ∫⁻ ω, X (pastMap (uShift ξ a u₀ ω)) *
        F (yProc ξ a (uShift ξ a u₀ ω) 0, fwdPath (uShift ξ a u₀ ω).1) ∂(palmLaw d a ξ μG) =
      ∫⁻ ω, H (fwdPath ω.1, pastMap ω) ∂(palmLaw d a ξ μG) := by
    simp_rw [hint]
    conv_rhs => rw [← map_uShift_palmLaw hξ ha hG u₀]
    rw [lintegral_map hm (measurable_uShift hξ ha u₀)]
  rw [h1, ← lintegral_map hH hΞ, map_fwd_past_palmLaw, lintegral_prod_symm _ hH.aemeasurable,
    lintegral_map (hH.lintegral_prod_left') measurable_pastMap]
  refine lintegral_congr fun ω => ?_
  simp only [H, Ŷ]
  rw [yProc_zero_eq_pastMap hξ ha ω]
  exact lintegral_const_mul (f := fun x => F (qProc ξ (pastMap ω) 0 / ξ ^ 2, x)) _
    (hF.comp (measurable_const.prodMk measurable_id))

/-! ### Lemma B2.4 -/

/-- **Lemma B2.4**: `E_* Y₀^κ < ∞` for every `κ > −1 − 2a/ξ`. -/
theorem lintegral_yProc_zero_rpow_palmLaw_lt_top (hξ : 0 < ξ) (ha : 0 < a) {κ : ℝ} (hκ : -1 - 2 * a / ξ < κ) :
    ∫⁻ ω, ENNReal.ofReal (yProc ξ a ω 0 ^ κ) ∂(palmLaw d a ξ μG) < ∞ := by
  set c := ∫ ω, qProc ξ ω 0 ∂(envLaw₀ d a μG)
  have hc := integral_qProc_zero_pos (μG := μG) hξ ha
  have hmY : Measurable fun ω : envSpace d => ENNReal.ofReal (yProc ξ a ω 0 ^ κ) :=
    ENNReal.measurable_ofReal.comp (((measurable_yProc_uncurry hξ ha).comp
      (measurable_const.prodMk measurable_id)).pow_const κ)
  rw [lintegral_palmLaw hmY]
  -- the integrand is `c⁻¹ ξ^{-2κ} q(0)^{1+κ}` on `Ω_good`
  have hpt : ∀ᵐ ω ∂(envLaw₀ d a μG),
      ENNReal.ofReal (qProc ξ ω 0 / c) * ENNReal.ofReal (yProc ξ a ω 0 ^ κ) =
        ENNReal.ofReal (c⁻¹ * (ξ ^ 2) ^ (-κ)) * ENNReal.ofReal (qProc ξ ω 0 ^ (1 + κ)) := by
    filter_upwards [ae_goodSet a μG] with ω hω
    have hq := qProc_pos hξ ha hω 0
    rw [← ENNReal.ofReal_mul (div_nonneg hq.le hc.le), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [yProc, tClock_zero hξ ha, Real.div_rpow hq.le (by positivity), Real.rpow_add hq, Real.rpow_one,
      Real.rpow_neg (by positivity)]
    have hc' : c ≠ 0 := hc.ne'
    field_simp
    rfl
  rw [lintegral_congr_ae hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  rcases le_or_gt 0 (1 + κ) with h | h
  · exact lintegral_qProc_zero_rpow_lt_top hξ ha μG h
  · -- negative range: `q(0)^{1+κ} = J_0^r`, `r = −(1+κ) ∈ (0, 2a/ξ)`
    have hr : 0 < -(1 + κ) := by linarith
    have hr' : -(1 + κ) < 2 * a / ξ := by linarith
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr_ae ?_)) (lintegral_jInt_zero_rpow_lt_top hξ ha μG hr hr')
    filter_upwards [ae_goodSet a μG] with ω hω
    congr 1
    rw [qProc_zero_eq hω, one_div, Real.inv_rpow (jInt_pos hξ ha hω 0).le, ← Real.rpow_neg
      (jInt_pos hξ ha hω 0).le]

end Hyp

end ConformalDimension.Radial
