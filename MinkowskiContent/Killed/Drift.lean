import MinkowskiContent.Killed.Reflection
import QuantumZipper.Proofs.Probability.CameronMartin
import LBMHigherDim.DMS.Unique

/-!
# Killed Brownian motion with drift: Cameron–Martin (blueprint C, node K2 (a))

Source: [MC] §6.1 (the Cameron–Martin formula for `p^μ_t`), §10; blueprint `blueprint/C.md` §C.K, node **K2 (a)**.

* `lintegral_addDriftStop` (Cameron–Martin on the canonical space): `E[G(w + μ(·∧t))] = E[G(w) e^{μw_t - μ²t/2}]` for every
  Borel `G ≥ 0` on `C([0,∞), ℝ)`;
* `setLIntegral_survSet_drift_eq` (**K2 (a)**): for `t > 0`, every real `y`, every drift `μ` and Borel `f ≥ 0`,
  `E[f(y + μt + w_t); min_{u≤t}(y + μu + w_u) > 0] = ∫_0^∞ f(z) p^{μ,+}_t(y,z) dz`;
* the same for the canonical drifted law `driftBMLaw μ 0` (`setLIntegral_driftBMLaw_eq`) and for any process with the
  Wiener law (`setLIntegral_survSet_drift_eq_of_map`).

Proof: QuantumZipper's Gaussian tilt `map_tiltMeasure_path` for the centred Gaussian process `(w_u)_{u ≥ 0}` and
`σ = μ δ_t` (covariance shift `μ (u ∧ t)`, norm `μ² t`), transferred from `ℝ≥0 → ℝ` to `C([0,∞), ℝ)` by LBMHigherDim's
`ext_law_nnreal`; then K1 applied to `f(z) e^{μ(z-y) - μ²t/2}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace MinkowskiContent.Killed

open LBMHigherDim LBMHigherDim.DMS QuantumZipper.CameronMartin

/-! ### Cameron–Martin on the canonical space -/

/-- The path `w + μ (· ∧ t)`. -/
def addDriftStop (μ : ℝ) (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun u => w u + μ * ((min u t : ℝ≥0) : ℝ), by fun_prop⟩

@[simp] theorem addDriftStop_apply (μ : ℝ) (t u : ℝ≥0) (w : C(ℝ≥0, ℝ)) :
    addDriftStop μ t w u = w u + μ * ((min u t : ℝ≥0) : ℝ) := rfl

theorem measurable_addDriftStop (μ : ℝ) (t : ℝ≥0) : Measurable (addDriftStop μ t) :=
  ContinuousMap.measurable_iff_eval.2 fun u => (continuous_eval_const u).measurable.add_const _

/-- A finitely supported sum over `single t μ`. -/
theorem sum_support_single_mul (t : ℝ≥0) (μ : ℝ) (F : ℝ≥0 → ℝ) :
    ∑ i ∈ (Finsupp.single t μ).support, (Finsupp.single t μ) i * F i = μ * F t := by
  by_cases hμ : μ = 0
  · simp [hμ]
  · rw [Finsupp.support_single t hμ, Finset.sum_singleton, Finsupp.single_eq_same]

theorem isPreBrownianReal_realWienerLaw :
    IsPreBrownianReal (fun t (w : C(ℝ≥0, ℝ)) => w t) BouRabeeGwynne.realWienerLaw :=
  BouRabeeGwynne.isBrownianReal_realWienerLaw.toIsPreBrownianReal

theorem covShift_single_realWienerLaw (μ : ℝ) (t j : ℝ≥0) :
    covShift (fun u (w : C(ℝ≥0, ℝ)) => w u) BouRabeeGwynne.realWienerLaw (Finsupp.single t μ) j =
      μ * ((min j t : ℝ≥0) : ℝ) := by
  rw [covShift, sum_support_single_mul t μ fun i => covK _ _ j i, covK,
    isPreBrownianReal_realWienerLaw.covariance_eval j t]

theorem tiltDensity_single_realWienerLaw (μ : ℝ) (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) :
    tiltDensity (fun u (w : C(ℝ≥0, ℝ)) => w u) BouRabeeGwynne.realWienerLaw (Finsupp.single t μ) w =
      exp (μ * w t - μ ^ 2 * t / 2) := by
  rw [tiltDensity, comb, covNorm, sum_support_single_mul t μ fun i => w i,
    sum_support_single_mul t μ fun i => covShift _ _ _ i, covShift_single_realWienerLaw, min_self]
  ring_nf

/-- **Cameron–Martin, law form** on `C([0,∞), ℝ)`: the Wiener law tilted by `e^{μw_t - μ²t/2}` is the law of
`w + μ(·∧t)`. -/
theorem tiltMeasure_eq_map_addDriftStop (μ : ℝ) (t : ℝ≥0) :
    tiltMeasure (fun u (w : C(ℝ≥0, ℝ)) => w u) BouRabeeGwynne.realWienerLaw (Finsupp.single t μ) =
      BouRabeeGwynne.realWienerLaw.map (addDriftStop μ t) := by
  set W := BouRabeeGwynne.realWienerLaw
  set X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun u w => w u
  have hX : IsGaussianProcess X W := isPreBrownianReal_realWienerLaw.isGaussianProcess
  have hmeas : ∀ u, Measurable (X u) := fun u => (continuous_eval_const u).measurable
  have hcent : ∀ u, ∫ w, X u w ∂W = 0 := fun u => isPreBrownianReal_realWienerLaw.integral_eval u
  have := isProbabilityMeasure_tiltMeasure hX hmeas hcent (Finsupp.single t μ)
  have : IsProbabilityMeasure (W.map (addDriftStop μ t)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_addDriftStop μ t).aemeasurable).2 inferInstance
  have hpath := map_tiltMeasure_path hX hmeas hcent (Finsupp.single t μ)
  refine ext_law_nnreal fun I => ?_
  have hc : Measurable fun (w : C(ℝ≥0, ℝ)) (j : ℝ≥0) => X j w := measurable_pi_iff.2 hmeas
  have hc' : Measurable fun (w : C(ℝ≥0, ℝ)) (j : ℝ≥0) => X j w + covShift X W (Finsupp.single t μ) j :=
    measurable_pi_iff.2 fun j => (hmeas j).add_const _
  have hR : Measurable fun g : ℝ≥0 → ℝ => I.restrict g := Finset.measurable_restrict I
  have e1 : (tiltMeasure X W (Finsupp.single t μ)).map (fun f : C(ℝ≥0, ℝ) => I.restrict f) =
      ((tiltMeasure X W (Finsupp.single t μ)).map fun (w : C(ℝ≥0, ℝ)) (j : ℝ≥0) => X j w).map
        fun g : ℝ≥0 → ℝ => I.restrict g := by
    rw [Measure.map_map hR hc]
    rfl
  rw [e1, hpath, Measure.map_map hR hc', Measure.map_map (measurable_finsetRestrict I) (measurable_addDriftStop μ t)]
  congr 1
  funext w
  ext j
  simp only [Function.comp_apply, Finset.restrict, addDriftStop_apply, X]
  rw [covShift_single_realWienerLaw]

/-- **Cameron–Martin** on the canonical space: `E[G(w + μ(·∧t))] = E[G(w) e^{μw_t - μ²t/2}]` for Borel `G ≥ 0`. -/
theorem lintegral_addDriftStop (μ : ℝ) (t : ℝ≥0) {G : C(ℝ≥0, ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ w, G (addDriftStop μ t w) ∂BouRabeeGwynne.realWienerLaw =
      ∫⁻ w, G w * ENNReal.ofReal (exp (μ * w t - μ ^ 2 * t / 2)) ∂BouRabeeGwynne.realWienerLaw := by
  set W := BouRabeeGwynne.realWienerLaw
  have hmeas : ∀ u, Measurable fun w : C(ℝ≥0, ℝ) => w u := fun u => (continuous_eval_const u).measurable
  have hd : Measurable fun w : C(ℝ≥0, ℝ) =>
      ((tiltDensity (fun u (w : C(ℝ≥0, ℝ)) => w u) W (Finsupp.single t μ) w).toNNReal : ℝ≥0∞) :=
    (measurable_tiltDensity isPreBrownianReal_realWienerLaw.isGaussianProcess hmeas _).real_toNNReal.coe_nnreal_ennreal
  rw [← lintegral_map hG (measurable_addDriftStop μ t), ← tiltMeasure_eq_map_addDriftStop, tiltMeasure,
    lintegral_withDensity_eq_lintegral_mul _ hd hG]
  refine lintegral_congr fun w => ?_
  simp only [Pi.mul_apply]
  rw [mul_comm, tiltDensity_single_realWienerLaw]
  rfl

/-! ### K2 (a) -/

theorem addDriftStop_mem_survSet_iff (y μ : ℝ) (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) :
    addDriftStop μ t w ∈ survSet y 0 t ↔ w ∈ survSet y μ t := by
  simp only [survSet, mem_ofPred_eq, addDriftStop_apply, zero_mul, add_zero]
  constructor
  · intro h u hu
    have := h u hu
    rw [min_eq_left hu] at this
    linarith
  · intro h u hu
    rw [min_eq_left hu]
    linarith [h u hu]

/-- For `y ≤ 0` the survival event is null. -/
theorem realWienerLaw_survSet_of_nonpos {y : ℝ} (hy : y ≤ 0) (μ : ℝ) (t : ℝ≥0) :
    BouRabeeGwynne.realWienerLaw (survSet y μ t) = 0 := by
  refine measure_mono_null (t := {w : C(ℝ≥0, ℝ) | w 0 ≠ 0}) (fun w hw => ?_) ?_
  · have := hw 0 (by simp)
    simp only [NNReal.coe_zero, mul_zero, add_zero] at this
    exact fun h0 => by rw [h0] at this; linarith
  · exact ae_iff.1 ae_realWiener_zero

/-- **K2 (a)** (blueprint C; [MC] §6.1, §10): for `t > 0`, every starting point `y` (for `y ≤ 0` both sides vanish),
every drift `μ` and every Borel `f ≥ 0`, `E[f(y + μt + w_t); min_{u≤t}(y + μu + w_u) > 0] = ∫_0^∞ f(z) p^{μ,+}_t(y,z) dz`
under the Wiener law. -/
theorem setLIntegral_survSet_drift_eq (μ y : ℝ) {t : ℝ≥0} (ht : 0 < t) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w in survSet y μ t, f (y + μ * t + w t) ∂BouRabeeGwynne.realWienerLaw =
      ∫⁻ z in Ioi 0, f z * ENNReal.ofReal (killedDriftDens μ t y z) := by
  set W := BouRabeeGwynne.realWienerLaw
  rcases le_or_gt y 0 with hy | hy
  · -- both sides vanish
    rw [setLIntegral_measure_zero _ _ (realWienerLaw_survSet_of_nonpos hy μ t)]
    symm
    refine setLIntegral_eq_zero measurableSet_Ioi fun z hz => ?_
    have hz : 0 < z := hz
    have hk : killedDriftDens μ t y z ≤ 0 := by
      refine mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le ?_
      rw [killedDens, sub_nonpos]
      exact heatDens_le_heatDens_of_sq_le (by exact_mod_cast ht) (by nlinarith)
    simp [ENNReal.ofReal_of_nonpos hk]
  have hS0 : MeasurableSet (survSet y 0 t) := measurableSet_survSet y 0 t
  have hSμ : MeasurableSet (survSet y μ t) := measurableSet_survSet y μ t
  have hev : Measurable fun w : C(ℝ≥0, ℝ) => w t := (continuous_eval_const t).measurable
  set G : C(ℝ≥0, ℝ) → ℝ≥0∞ := (survSet y 0 t).indicator fun v => f (y + v t)
  have hG : Measurable G := (hf.comp (measurable_const.add hev)).indicator hS0
  have h1 : ∫⁻ w in survSet y μ t, f (y + μ * t + w t) ∂W = ∫⁻ w, G (addDriftStop μ t w) ∂W := by
    rw [← lintegral_indicator hSμ]
    refine lintegral_congr fun w => ?_
    by_cases hw : w ∈ survSet y μ t
    · have hw' : addDriftStop μ t w ∈ survSet y 0 t := (addDriftStop_mem_survSet_iff y μ t w).2 hw
      rw [indicator_of_mem hw]
      simp only [G]
      rw [indicator_of_mem hw', addDriftStop_apply, min_self]
      ring_nf
    · have hw' : addDriftStop μ t w ∉ survSet y 0 t := fun h => hw ((addDriftStop_mem_survSet_iff y μ t w).1 h)
      rw [indicator_of_notMem hw]
      simp only [G]
      rw [indicator_of_notMem hw']
  set f' : ℝ → ℝ≥0∞ := fun z => f z * ENNReal.ofReal (exp (μ * (z - y) - μ ^ 2 * t / 2))
  have hf' : Measurable f' := hf.mul (by fun_prop)
  have h2 : ∫⁻ w, G w * ENNReal.ofReal (exp (μ * w t - μ ^ 2 * t / 2)) ∂W = ∫⁻ w in survSet y 0 t, f' (y + w t) ∂W := by
    rw [← lintegral_indicator hS0]
    refine lintegral_congr fun w => ?_
    by_cases hw : w ∈ survSet y 0 t
    · simp only [G, f', indicator_of_mem hw]
      ring_nf
    · simp only [G, indicator_of_notMem hw, zero_mul]
  rw [h1, lintegral_addDriftStop μ t hG, h2, setLIntegral_survSet_eq hy ht hf']
  refine setLIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
  simp only [f', killedDriftDens]
  rw [mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le]

/-- **K2 (a) as an identity of measures**: for `t > 0`, the law of `y + μt + w_t` on the survival event is
`p^{μ,+}_t(y,z) dz` on `(0,∞)` (every real `y`; for `y ≤ 0` both sides vanish). -/
theorem map_restrict_survSet_drift_eq (μ y : ℝ) {t : ℝ≥0} (ht : 0 < t) :
    (BouRabeeGwynne.realWienerLaw.restrict (survSet y μ t)).map (fun w => y + μ * t + w t) =
      (volume.restrict (Ioi 0)).withDensity fun z => ENNReal.ofReal (killedDriftDens μ t y z) := by
  have hev : Measurable fun w : C(ℝ≥0, ℝ) => y + μ * t + w t :=
    measurable_const.add (continuous_eval_const t).measurable
  ext B hB
  rw [Measure.map_apply hev hB, withDensity_apply _ hB, Measure.restrict_restrict hB]
  have h := setLIntegral_survSet_drift_eq μ y ht (measurable_one.indicator hB)
  have hL : ∫⁻ w in survSet y μ t, B.indicator (1 : ℝ → ℝ≥0∞) (y + μ * t + w t) ∂BouRabeeGwynne.realWienerLaw =
      (BouRabeeGwynne.realWienerLaw.restrict (survSet y μ t)) ((fun w => y + μ * t + w t) ⁻¹' B) := by
    rw [← lintegral_indicator_one (hev hB)]
    refine lintegral_congr fun w => ?_
    by_cases hw : y + μ * t + w t ∈ B
    · rw [indicator_of_mem hw, indicator_of_mem (show w ∈ (fun w => y + μ * t + w t) ⁻¹' B from hw)]
      rfl
    · rw [indicator_of_notMem hw, indicator_of_notMem (show w ∉ (fun w => y + μ * t + w t) ⁻¹' B from hw)]
  have hR : ∫⁻ z in Ioi 0, B.indicator (1 : ℝ → ℝ≥0∞) z * ENNReal.ofReal (killedDriftDens μ t y z) =
      ∫⁻ z in B ∩ Ioi 0, ENNReal.ofReal (killedDriftDens μ t y z) := by
    rw [← setLIntegral_indicator hB]
    refine setLIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz, indicator_of_mem hz, Pi.one_apply, one_mul]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, zero_mul]
  rw [← hL, h, hR]

/-- **K2 (a), real form**: for `t > 0`, `y ≥ 0` and every Borel `f : ℝ → ℝ`,
`E[f(y + μt + w_t); min_{u≤t}(y + μu + w_u) > 0] = ∫_0^∞ p^{μ,+}_t(y,z) f(z) dz` (Bochner integrals; both sides are
`0` when the integrals do not converge). -/
theorem setIntegral_survSet_drift_eq (μ : ℝ) {y : ℝ} (hy : 0 ≤ y) {t : ℝ≥0} (ht : 0 < t) {f : ℝ → ℝ}
    (hf : Measurable f) :
    ∫ w in survSet y μ t, f (y + μ * t + w t) ∂BouRabeeGwynne.realWienerLaw =
      ∫ z in Ioi 0, killedDriftDens μ t y z * f z := by
  have hev : Measurable fun w : C(ℝ≥0, ℝ) => y + μ * t + w t :=
    measurable_const.add (continuous_eval_const t).measurable
  rw [← integral_map hev.aemeasurable hf.aestronglyMeasurable, map_restrict_survSet_drift_eq μ y ht,
    integral_withDensity_eq_integral_toReal_smul (measurable_killedDriftDens μ t y).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
  rw [ENNReal.toReal_ofReal (killedDriftDens_nonneg _ _ hy (le_of_lt hz)), smul_eq_mul]

/-- **K2 (a)** for the canonical drifted law `driftBMLaw μ 0` (`V = w + μ·`). -/
theorem setLIntegral_driftBMLaw_eq (μ y : ℝ) {t : ℝ≥0} (ht : 0 < t) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ V in {V : C(ℝ≥0, ℝ) | ∀ u ≤ t, 0 < y + V u}, f (y + V t) ∂(driftBMLaw μ 0) =
      ∫⁻ z in Ioi 0, f z * ENNReal.ofReal (killedDriftDens μ t y z) := by
  have hD := ConformalDimension.Radial.measurable_driftPath μ 0
  have hS : MeasurableSet {V : C(ℝ≥0, ℝ) | ∀ u ≤ t, 0 < y + V u} := by
    have e : {V : C(ℝ≥0, ℝ) | ∀ u ≤ t, 0 < y + V u} = survSet y 0 t := by
      ext V; simp [survSet]
    rw [e]
    exact measurableSet_survSet y 0 t
  have hev : Measurable fun V : C(ℝ≥0, ℝ) => f (y + V t) :=
    hf.comp (measurable_const.add (continuous_eval_const t).measurable)
  rw [driftBMLaw, setLIntegral_map hS hev hD, ← setLIntegral_survSet_drift_eq μ y ht hf]
  have e : driftPath μ 0 ⁻¹' {V : C(ℝ≥0, ℝ) | ∀ u ≤ t, 0 < y + V u} = survSet y μ t := by
    ext w
    simp only [mem_preimage, mem_ofPred_eq, ConformalDimension.Radial.driftPath_apply', zero_add, survSet]
    constructor
    · intro h u hu
      linarith [h u hu]
    · intro h u hu
      linarith [h u hu]
  rw [e]
  refine setLIntegral_congr_fun (measurableSet_survSet y μ t) fun w _ => ?_
  simp only [ConformalDimension.Radial.driftPath_apply', zero_add]
  ring_nf

/-- **K2 (a), transported**: for any process `B : Ω → C([0,∞), ℝ)` with the Wiener law. -/
theorem setLIntegral_survSet_drift_eq_of_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Ω → C(ℝ≥0, ℝ)} (hB : Measurable B) (hlaw : P.map B = BouRabeeGwynne.realWienerLaw) (μ y : ℝ) {t : ℝ≥0}
    (ht : 0 < t) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in {ω | ∀ u ≤ t, 0 < y + μ * u + B ω u}, f (y + μ * t + B ω t) ∂P =
      ∫⁻ z in Ioi 0, f z * ENNReal.ofReal (killedDriftDens μ t y z) := by
  have hev : Measurable fun w : C(ℝ≥0, ℝ) => f (y + μ * t + w t) :=
    hf.comp (measurable_const.add (continuous_eval_const t).measurable)
  rw [← setLIntegral_survSet_drift_eq μ y ht hf, ← hlaw, setLIntegral_map (measurableSet_survSet y μ t) hev hB]
  rfl

end MinkowskiContent.Killed
