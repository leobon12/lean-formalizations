import MinkowskiContent.Identify.Indep
import MinkowskiContent.Identify.Const
import LBMHigherDim.GMC.Mart.Closure

/-!
# The conditional expectation of the mollified chaos of `h̄` given `𝓖_t` (packet MC-7)

For `f ≥ 0` continuous with compact support **vanishing on the `η`-neighbourhood of the unit sphere**
(`f x ≠ 0 → η ≤ ||x| − 1|`), `t ≥ 0` with `e^{-t} ≤ η/8` and `0 < δ ≤ η/4`, GMCTilings' mollified mass
`µ^δ(f) = gmcInt γ h̄ δ f` satisfies, for every `A ∈ 𝓖_t = 𝓕_t ⊔ σ(X₁(0))`,

  `E[1_A µ^δ(f)] = mgfX(e^t δ) · E[1_A e^{−γ X₁(0)} gmcInt γ (X_t + G) δ f]`   (`setLIntegral_gmcInt_hbar`),

hence `E[µ^δ(f) | 𝓖_t] = mgfX(e^t δ) · e^{−γ X₁(0)} gmcInt γ (X_t + G) δ f` (`condExp_gmcInt_hbar`, `δ ≤ 1`).

Proof: on the a.s. event `goodSet`, `gmcDens γ h̄ δ x = e^{γ ⟨X^{<e^{-t}}, ρ_{δ,x}⟩} · gmcDens γ (X_t + G) δ x ·
e^{−γ X₁(0)}` (`gmcDens_hbar_eq`); Tonelli; for `x` in the support of `f` the first factor is measurable for the fine
field near `x`, independent of `𝓖_t` (`indep_fieldSigmaOn_gSigma`), with mean `mgfX(e^t δ)` (stationarity,
`lintegral_exp_mollField_fineX`); Tonelli back.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warn.classDefReducibility false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (DistRd TestRd ofCont addFun addConst affineComp sphereAvg sphereAvgSeq unitSphereProb
  fieldSigmaOn)
open ConformalDimension.Chaos (hbar)
open MinkowskiContent.Field
open GMCTilings (mollField mollTest gmcDens gmcInt gmcConst)

namespace MinkowskiContent.Identify

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- `e^{−γ X₁(0)} gmcInt γ (X_t + G) δ f`: the `𝓖_t`-measurable factor of `E[µ^δ(f) | 𝓖_t]`. -/
def condMass [NeZero d] (P : Measure Ω) (W : WN d → Ω → ℝ) (γ t δ : ℝ) (f : Rd d → ℝ) (ω : Ω) : ℝ :=
  Real.exp (-(γ * xAvg P W ω)) * gmcInt γ (ofCont (cShift P W t ω)) δ f

theorem condMass_nonneg [NeZero d] (γ t : ℝ) {δ : ℝ} (hδ : 0 < δ) {f : Rd d → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (ω : Ω) : 0 ≤ condMass P W γ t δ f ω :=
  mul_nonneg (Real.exp_pos _).le (GMCTilings.gmcInt_nonneg γ _ hδ hf0)

theorem measurable_gmcInt_cShift_gSigma [NeZero d] (hW : IsWhiteNoise P W) (γ : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {δ : ℝ} (hδ : 0 < δ) {f : Rd d → ℝ} (hf : Measurable f) :
    Measurable[gSigma P W t] fun ω => gmcInt γ (ofCont (cShift P W t ω)) δ f := by
  have hc : Measurable[gSigma P W t] (cShift P W t) :=
    (measurable_cShift_filt hW ht).mono (filt_le_gSigma t) le_rfl
  exact (GMCTilings.measurable_gmcInt γ hδ f hf).comp
    (@HigherDimLQGMetric.Measurable.ofCont d Ω (gSigma P W t) _ hc)

theorem measurable_condMass_gSigma [NeZero d] (hW : IsWhiteNoise P W) (γ : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {δ : ℝ} (hδ : 0 < δ) {f : Rd d → ℝ} (hf : Measurable f) :
    Measurable[gSigma P W t] (condMass P W γ t δ f) :=
  ((measurable_xAvg_gSigma t).const_mul γ).neg.exp.mul (measurable_gmcInt_cShift_gSigma hW γ ht hδ hf)

theorem measurable_condMass [NeZero d] (hW : IsWhiteNoise P W) (γ : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {δ : ℝ} (hδ : 0 < δ) {f : Rd d → ℝ} (hf : Measurable f) :
    Measurable (condMass P W γ t δ f) :=
  (measurable_condMass_gSigma hW γ ht hδ hf).mono (gSigma_le hW t) le_rfl

/-! ## The lintegral identity -/

/-- **`E[1_A µ^δ(f)] = mgfX(e^t δ) E[1_A e^{−γX₁(0)} gmcInt γ (X_t + G) δ f]`** for `A ∈ 𝓖_t`. -/
theorem setLIntegral_gmcInt_hbar [NeZero d] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) (γ : ℝ)
    {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x)
    {η : ℝ} (hη : 0 < η) (hfη : ∀ x, f x ≠ 0 → η ≤ |‖x‖ - 1|)
    {t : ℝ} (ht : 0 ≤ t) (htη : Real.exp (-t) ≤ η / 8) {δ : ℝ} (hδ : 0 < δ) (hδη : δ ≤ η / 4)
    {A : Set Ω} (hA : MeasurableSet[gSigma P W t] A) :
    ∫⁻ ω in A, ENNReal.ofReal (gmcInt γ (hbar P W ω) δ f) ∂P =
      mgfX d γ (Real.exp t * δ) * ∫⁻ ω in A, ENNReal.ofReal (condMass P W γ t δ f ω) ∂P := by
  have hd1 : 1 ≤ d := by omega
  have := hW.isProbabilityMeasure
  have hAm : MeasurableSet A := gSigma_le hW t _ hA
  -- the two factors
  set Φ₁ : Ω → Rd d → ℝ≥0∞ := fun ω x => ENNReal.ofReal (Real.exp (γ * mollField (fineX P W t ω) δ x))
    with hΦ₁
  set Φ₂ : Ω → Rd d → ℝ≥0∞ := fun ω x => ENNReal.ofReal (f x * gmcDens γ (ofCont (cShift P W t ω)) δ x *
    Real.exp (-(γ * xAvg P W ω))) with hΦ₂
  have hΦ₁m : Measurable (Function.uncurry Φ₁) := by
    have h1 : Measurable fun q : Ω × Rd d => mollField (fineX P W t q.1) δ q.2 :=
      (GMCTilings.measurable_mollField_uncurry hδ).comp
        (((measurable_fineX hW t).comp measurable_fst).prodMk measurable_snd)
    exact ((h1.const_mul γ).exp).ennreal_ofReal
  have hΦ₂m : Measurable (Function.uncurry Φ₂) := by
    have h1 : Measurable fun q : Ω × Rd d => mollField (ofCont (cShift P W t q.1)) δ q.2 :=
      (GMCTilings.measurable_mollField_uncurry hδ).comp
        (((HigherDimLQGMetric.Measurable.ofCont (measurable_cShift t)).comp measurable_fst).prodMk
          measurable_snd)
    have h2 : Measurable fun q : Ω × Rd d => gmcDens γ (ofCont (cShift P W t q.1)) δ q.2 := by
      unfold gmcDens
      exact measurable_const.mul ((h1.const_mul γ).exp)
    exact (((hf.measurable.comp measurable_snd).mul h2).mul
      ((((measurable_xAvg hW).comp measurable_fst).const_mul γ).neg.exp)).ennreal_ofReal
  -- Step 1: the integrand factorizes on the good event
  have hstep1 : ∀ᵐ ω ∂P, ENNReal.ofReal (gmcInt γ (hbar P W ω) δ f) = ∫⁻ x, Φ₁ ω x * Φ₂ ω x := by
    filter_upwards [ae_mem_goodSet hd hW] with ω hω
    have hint := GMCTilings.integrable_mul_gmcDens γ (hbar P W ω) hδ hf hfc
    rw [GMCTilings.gmcInt, ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x => mul_nonneg (hf0 x) (GMCTilings.gmcDens_pos γ _ hδ x).le)]
    refine lintegral_congr fun x => ?_
    simp only [hΦ₁, hΦ₂]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, gmcDens_hbar_eq hd1 hω t γ hδ x]
    congr 1
    ring
  -- Step 3: the factorization for each `x`
  have hstep3 : ∀ x, ∫⁻ ω in A, Φ₁ ω x * Φ₂ ω x ∂P =
      mgfX d γ (Real.exp t * δ) * ∫⁻ ω in A, Φ₂ ω x ∂P := by
    intro x
    by_cases hfx : f x = 0
    · have h0 : ∀ ω, Φ₂ ω x = 0 := fun ω => by simp [hΦ₂, hfx]
      simp only [h0, mul_zero, lintegral_const, zero_mul]
    have hx := hfη x hfx
    have hsupp : tsupport (mollTest δ x : Rd d → ℝ) ⊆ Metric.ball x (2 * δ) :=
      (GMCTilings.tsupport_mollTest_subset hδ x).trans (Metric.closedBall_subset_ball (by linarith))
    have hMf : fieldSigmaOn (fineX P W t) (Metric.ball x (2 * δ)) ≤ ‹MeasurableSpace Ω› :=
      fieldSigmaOn_le (measurable_fineX hW t) _
    have hind := indep_fieldSigmaOn_gSigma hd hW ht hη hδη htη hx
    have hf1 : Measurable[fieldSigmaOn (fineX P W t) (Metric.ball x (2 * δ))] fun ω => Φ₁ ω x :=
      (((measurable_apply_fieldSigmaOn (fineX P W t) hsupp).const_mul γ).exp).ennreal_ofReal
    have hf2 : Measurable[gSigma P W t] fun ω => A.indicator (fun ω => Φ₂ ω x) ω := by
      have hg : Measurable[gSigma P W t] fun ω => gmcDens γ (ofCont (cShift P W t ω)) δ x := by
        have hc : Measurable[gSigma P W t] (cShift P W t) :=
          (measurable_cShift_filt hW ht).mono (filt_le_gSigma t) le_rfl
        unfold gmcDens
        exact measurable_const.mul (((GMCTilings.measurable_mollField_left δ x).comp
          (@HigherDimLQGMetric.Measurable.ofCont d Ω (gSigma P W t) _ hc)).const_mul γ).exp
      have h2 : Measurable[gSigma P W t] fun ω => Φ₂ ω x :=
        ((measurable_const.mul hg).mul ((measurable_xAvg_gSigma t).const_mul γ).neg.exp).ennreal_ofReal
      exact h2.indicator hA
    have hprod := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace hMf
      (gSigma_le hW t) hind hf1 hf2
    have e1 : ∫⁻ ω in A, Φ₁ ω x * Φ₂ ω x ∂P = ∫⁻ ω, Φ₁ ω x * A.indicator (fun ω => Φ₂ ω x) ω ∂P := by
      rw [← lintegral_indicator hAm]
      refine lintegral_congr fun ω => ?_
      by_cases hω : ω ∈ A <;> simp [hω]
    rw [e1, hprod, lintegral_indicator hAm, lintegral_exp_mollField_fineX hW γ ht hδ x]
  -- Step 2/4: Tonelli
  have hm12 : AEMeasurable (Function.uncurry fun ω x => Φ₁ ω x * Φ₂ ω x) ((P.restrict A).prod volume) :=
    (hΦ₁m.mul hΦ₂m).aemeasurable
  have hm2 : AEMeasurable (Function.uncurry fun x ω => Φ₂ ω x) (volume.prod (P.restrict A)) :=
    (hΦ₂m.comp measurable_swap).aemeasurable
  calc ∫⁻ ω in A, ENNReal.ofReal (gmcInt γ (hbar P W ω) δ f) ∂P
      = ∫⁻ ω in A, (∫⁻ x, Φ₁ ω x * Φ₂ ω x) ∂P := lintegral_congr_ae (ae_restrict_of_ae hstep1)
    _ = ∫⁻ x, (∫⁻ ω in A, Φ₁ ω x * Φ₂ ω x ∂P) := lintegral_lintegral_swap hm12
    _ = ∫⁻ x, mgfX d γ (Real.exp t * δ) * (∫⁻ ω in A, Φ₂ ω x ∂P) := lintegral_congr hstep3
    _ = mgfX d γ (Real.exp t * δ) * ∫⁻ x, (∫⁻ ω in A, Φ₂ ω x ∂P) := by
        rw [lintegral_const_mul]
        exact (hΦ₂m.comp measurable_swap).lintegral_prod_right'
    _ = mgfX d γ (Real.exp t * δ) * ∫⁻ ω in A, (∫⁻ x, Φ₂ ω x) ∂P := by
        rw [lintegral_lintegral_swap hm2]
    _ = mgfX d γ (Real.exp t * δ) * ∫⁻ ω in A, ENNReal.ofReal (condMass P W γ t δ f ω) ∂P := by
        congr 1
        refine lintegral_congr fun ω => ?_
        have hint := (GMCTilings.integrable_mul_gmcDens γ (ofCont (cShift P W t ω)) hδ hf hfc).mul_const
          (Real.exp (-(γ * xAvg P W ω)))
        rw [condMass, GMCTilings.gmcInt, mul_comm (Real.exp _), ← integral_mul_const,
          ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => mul_nonneg
            (mul_nonneg (hf0 x) (GMCTilings.gmcDens_pos γ _ hδ x).le) (Real.exp_pos _).le)]

/-! ## The conditional expectation -/

theorem integrable_gmcInt_hbar [NeZero d] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) (γ : ℝ) {f : Rd d → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Integrable (fun ω => gmcInt γ (hbar P W ω) δ f) P := by
  have := hW.isProbabilityMeasure
  exact ((GMCTilings.IsNormalizedLGF.isCovField hd
    (ConformalDimension.Chaos.isNormalizedLGF_hbar hd hW)).memLp_gmcInt hd γ hδ hδ1 hf hfc).integrable one_le_two

/-- **`E[µ^δ(f) | 𝓖_t] = mgfX(e^t δ) · e^{−γX₁(0)} gmcInt γ (X_t + G) δ f`** (`0 < δ ≤ min(η/4, 1)`), together with
the integrability of the right side. -/
theorem condExp_gmcInt_hbar [NeZero d] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) (γ : ℝ)
    {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x)
    {η : ℝ} (hη : 0 < η) (hfη : ∀ x, f x ≠ 0 → η ≤ |‖x‖ - 1|)
    {t : ℝ} (ht : 0 ≤ t) (htη : Real.exp (-t) ≤ η / 8) {δ : ℝ} (hδ : 0 < δ) (hδη : δ ≤ η / 4)
    (hδ1 : δ ≤ 1) :
    Integrable (condMass P W γ t δ f) P ∧
      (fun ω => (mgfX d γ (Real.exp t * δ)).toReal * condMass P W γ t δ f ω) =ᵐ[P]
        P[fun ω => gmcInt γ (hbar P W ω) δ f | gSigma P W t] := by
  have := hW.isProbabilityMeasure
  have hLi := integrable_gmcInt_hbar hd hW γ hf hfc hδ hδ1
  have hJm := measurable_condMass hW γ ht hδ hf.measurable
  have hJ0 := condMass_nonneg (P := P) (W := W) γ t hδ hf0
  have hpos := mgfX_pos (d := d) γ (Real.exp t * δ)
  have htop := mgfX_lt_top hW γ (Real.exp t * δ)
  have hall := setLIntegral_gmcInt_hbar hd hW γ hf hfc hf0 hη hfη ht htη hδ hδη
    (show MeasurableSet[gSigma P W t] univ from MeasurableSet.univ)
  simp only [Measure.restrict_univ] at hall
  have hJi : Integrable (condMass P W γ t δ f) P := by
    refine (lintegral_ofReal_ne_top_iff_integrable hJm.aestronglyMeasurable
      (ae_of_all _ hJ0)).1 fun h => ?_
    have h1 := hLi.lintegral_lt_top
    rw [hall, h, ENNReal.mul_top hpos.ne'] at h1
    exact lt_irrefl _ h1
  refine ⟨hJi, ae_eq_condExp_of_forall_setIntegral_eq (gSigma_le hW t) hLi
    (fun s _ _ => (hJi.const_mul _).integrableOn) (fun s hs _ => ?_) ?_⟩
  · have hsm : MeasurableSet s := gSigma_le hW t _ hs
    have hset := setLIntegral_gmcInt_hbar hd hW γ hf hfc hf0 hη hfη ht htη hδ hδη hs
    rw [integral_const_mul, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hJ0)
        hJm.aestronglyMeasurable.restrict,
      integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun ω => GMCTilings.gmcInt_nonneg γ _ hδ hf0) hLi.aestronglyMeasurable.restrict,
      hset, ENNReal.toReal_mul]
  · exact ⟨_, ((measurable_condMass_gSigma hW γ ht hδ hf.measurable).const_mul _).stronglyMeasurable,
      EventuallyEq.rfl⟩

end MinkowskiContent.Identify
