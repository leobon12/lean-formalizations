import AlmostSureLFPP.DirMain
import AlmostSureLFPP.AcvHeat

/-!
# J20, last part: the heat kernel, `StJ20h`

* `heat_rate`: `f ∗ p_{ε²/2} → f` uniformly on `ℝ²`, for bounded and uniformly continuous `f`.
* `isHeat_shift`: `X_ε + f ∗ p_{ε²/2} - c` is a heat version of `h + f - c`.
* `ae_heat_pull`: two heat versions of one field are equal for all `ε` at once, almost surely.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set TopologicalSpace
open PositiveQMetric NonposCharge
open HigherDimLQGMetric (IsNormalizedLGF addFun ofCont normLGFLaw)
open scoped ENNReal BoundedContinuousFunction

namespace AlmostSureLFPP.Dir

/-- **uniform convergence on the whole plane** -/
theorem heat_rate (f : Space 2 →ᵇ ℝ) (hu : UniformContinuous f) {η : ℝ} (hη : 0 < η) : ∀ᶠ ε : Scale in Assembly.smallScales, ∀ x, |Acv.heatExt f (ε.1, x) - f x| ≤ η := by
  have hs : (0 : ℝ) < 1 / 2 := by norm_num
  have h0 : ∀ u : ℂ, 0 ≤ LQGMetric.heatKernel (1 / 2) 0 u := fun u => by unfold LQGMetric.heatKernel; positivity
  have hi := LQGMetric.integrable_heatKernel _ hs 0
  have hb : ∀ x y, |f x - f y| ≤ 2 * ‖f‖ := fun x y => by
    have := f.dist_le_two_norm x y; rwa [Real.dist_eq] at this
  have h1 : Tendsto (fun q : Scale × Space 2 => ∫ u : ℂ, LQGMetric.heatKernel (1 / 2) 0 u * (f (q.2 + q.1.1 • planeIso u) - f q.2)) (Assembly.smallScales ×ˢ ⊤) (𝓝 (∫ _ : ℂ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => LQGMetric.heatKernel (1 / 2) 0 u * (2 * ‖f‖)) (Eventually.of_forall fun q => ?_) (Eventually.of_forall fun q => ae_of_all _ fun u => ?_) (hi.mul_const _) (ae_of_all _ fun u => ?_)
    · exact ((Acv.continuous_heatKernel_right _ _).mul ((f.continuous.comp (by fun_prop)).sub continuous_const)).aestronglyMeasurable
    · rw [norm_mul, Real.norm_of_nonneg (h0 u)]
      exact mul_le_mul_of_nonneg_left (hb _ _) (h0 u)
    · have h2 : Tendsto (fun q : Scale × Space 2 => f (q.2 + q.1.1 • planeIso u) - f q.2) (Assembly.smallScales ×ˢ ⊤) (𝓝 0) := by
        refine Metric.tendsto_nhds.2 fun r hr => ?_
        obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 hu r hr
        have h3 : 0 < δ / (2 * (‖planeIso u‖ + 1)) := by positivity
        filter_upwards [tendsto_fst.eventually (eventually_small h3)] with q hq
        have h4 : dist (f (q.2 + q.1.1 • planeIso u)) (f q.2) < r := by
          refine h ?_
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg q.1.2.le]
          rw [le_div_iff₀ (by positivity)] at hq
          have h5 : 0 < q.1.1 := q.1.2
          have h6 := norm_nonneg (planeIso u)
          nlinarith
        rwa [Real.dist_eq, sub_zero, ← Real.dist_eq]
      simpa using h2.const_mul (LQGMetric.heatKernel (1 / 2) 0 u)
  rw [integral_zero] at h1
  have h2 := Metric.tendsto_nhds.1 h1 η hη
  rw [← principal_univ, eventually_prod_principal_iff] at h2
  filter_upwards [h2] with ε hε x
  have h3 := hε x (mem_univ x)
  rw [Real.dist_eq, sub_zero] at h3
  refine le_of_eq_of_le (congrArg abs ?_) h3.le
  simp only [mul_sub]
  rw [integral_sub ?_ (hi.mul_const _), integral_mul_const, LQGMetric.integral_heatKernel _ hs, one_mul]; rfl
  refine Integrable.mono' (hi.mul_const ‖f‖) ((Acv.continuous_heatKernel_right _ _).mul (f.continuous.comp (by fun_prop))).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [norm_mul, Real.norm_of_nonneg (h0 u)]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (h0 u)

/-- `f ∗ p_{ε²/2}` as a continuous function -/
def heatC (f : Space 2 →ᵇ ℝ) (ε : Scale) : C(Space 2, ℝ) := ⟨fun x => Acv.heatExt f (ε.1, x), (Acv.continuous_heatExt f).comp (Continuous.prodMk_right _)⟩

theorem isHeat_shift {Ω : Type} [MeasurableSpace Ω] {P P' : Measure Ω} (hac : P' ≪ P) {h : Ω → Distribution 2} {X : Scale → Ω → C(Space 2, ℝ)} (hX : IsHeatConvolution P h X) (f : Space 2 →ᵇ ℝ) (c : ℝ) :
    IsHeatConvolution P' (fun ω => addFun (h ω) (f.toContinuousMap - ContinuousMap.const _ c)) fun ε ω => X ε ω + (heatC f ε - ContinuousMap.const _ c) := by
  refine ⟨fun ε z => ?_, ?_⟩
  · have hs : 0 < ε.1 ^ 2 / 2 := div_pos (pow_pos ε.2 2) two_pos
    let g : C(ℂ, ℝ) := (f.toContinuousMap - ContinuousMap.const _ c).comp ⟨planeIso, planeIso.continuous⟩
    have hg : ∀ w, |g w| ≤ ‖f‖ + |c| := fun w => (abs_sub _ _).trans (add_le_add_left (f.norm_coe_le_norm _) _)
    have h1 := LQGMetric.tendsto_ofCont_heatTrunc g _ hs z (LQGMetric.integrable_heatKernel_mul_of_bdd g _ hg _ hs z)
    have hi := LQGMetric.integrable_heatKernel _ hs z
    have h2 : ∫ w, LQGMetric.heatKernel (ε.1 ^ 2 / 2) z w * g w = heatC f ε (planeIso z) - c := by
      have e1 : heatC f ε (planeIso z) = ∫ w : ℂ, LQGMetric.heatKernel (ε.1 ^ 2 / 2) z w * f (planeIso w) := by
        change Acv.heatExt f (ε.1, planeIso z) = _
        rw [Acv.heatExt_eq, heatConv, planeIso.symm_apply_apply]
      have e2 : ∀ w, LQGMetric.heatKernel (ε.1 ^ 2 / 2) z w * g w = LQGMetric.heatKernel (ε.1 ^ 2 / 2) z w * f (planeIso w) - LQGMetric.heatKernel (ε.1 ^ 2 / 2) z w * c := fun w => mul_sub _ _ _
      have hi' : Integrable fun w => LQGMetric.heatKernel (ε.1 ^ 2 / 2) z w * f (planeIso w) := LQGMetric.integrable_heatKernel_mul_of_bdd (f.toContinuousMap.comp ⟨planeIso, planeIso.continuous⟩) ‖f‖ (fun w => f.norm_coe_le_norm _) _ hs z
      simp only [e2]
      rw [integral_sub hi' (hi.mul_const _), integral_mul_const, LQGMetric.integral_heatKernel _ hs, one_mul, e1]
    rw [h2] at h1
    filter_upwards [hac.ae_le (hX.version ε z)] with ω hω
    simp only [toPlane_addFun]
    exact hω.add h1
  · filter_upwards [hac.ae_le hX.joint] with ω hω
    exact hω.add (((Acv.continuous_heatExt f).comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).sub continuous_const)

/-- a heat version of the canonical field gives every heat version, for all `ε` at once -/
theorem ae_heat_pull {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure (Distribution 2)} {X₀ : Scale → Distribution 2 → C(Space 2, ℝ)} (hX₀ : IsHeatConvolution μ id X₀) {h : Ω → Distribution 2} (hm : AEMeasurable h P) (hμ : P.map h = μ)
    {X : Scale → Ω → C(Space 2, ℝ)} (hX : IsHeatConvolution P h X) : ∀ᵐ ω ∂P, ∀ ε, X₀ ε (h ω) = X ε ω := by
  subst hμ
  have h1 : ∀ᵐ ω ∂P, ∀ i j : ℕ, X₀ (denseSeq Scale i) (h ω) (denseSeq (Space 2) j) = X (denseSeq Scale i) ω (denseSeq (Space 2) j) := ae_all_iff.2 fun i => ae_all_iff.2 fun j => by
    filter_upwards [ae_of_ae_map hm (hX₀.version (denseSeq Scale i) (planeIso.symm (denseSeq (Space 2) j))), hX.version (denseSeq Scale i) (planeIso.symm (denseSeq (Space 2) j))] with ω h1 h2
    have h3 := tendsto_nhds_unique h1 h2
    simpa using h3
  filter_upwards [h1, ae_of_ae_map hm hX₀.joint, hX.joint] with ω h2 h3 h4 ε
  have h6 := Continuous.ext_on ((denseRange_denseSeq Scale).prodMap (denseRange_denseSeq (Space 2))) h3 h4 (by rintro _ ⟨⟨i, j⟩, rfl⟩; exact h2 i j)
  exact ContinuousMap.ext fun x => congrFun h6 (ε, x)

/-- **almost sure convergence for the heat kernel passes from one field to every other field** -/
theorem heat_conv {ψ q : ℝ} {D : Distribution 2 → LSCMetric (Space 2)} (hD : IsLQGMetric ψ q D) {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {h : Ω → Distribution 2} (hh : IsNormalizedLGF h P) {X : Scale → Ω → C(Space 2, ℝ)} (hX : IsHeatConvolution P h X) {h' : Ω' → Distribution 2} (hh' : IsNormalizedLGF h' P') {X' : Scale → Ω' → C(Space 2, ℝ)} (hX' : IsHeatConvolution P' h' X')
    {a : Scale → ℝ≥0∞} (h0 : ∀ ε, a ε ≠ 0) (h1 : ∀ ε, a ε ≠ ∞) (H : ∀ᵐ ω ∂P, LscConverges (fun ε p => (a ε)⁻¹ * lfppDist ψ (X ε ω) p) (D (h ω))) :
    ∀ᵐ ω ∂P', LscConverges (fun ε p => (a ε)⁻¹ * lfppDist ψ (X' ε ω) p) (D (h' ω)) := by
  have S := HigherDimLQGMetric.normLGFLaw_spec 2 le_rfl
  have := S.1
  obtain ⟨X₀, hX₀⟩ := Nzr.exists_isHeatConvolution (normLGFLaw 2) id S.2.1
  have M : Mdl (normLGFLaw 2) X₀ D := ⟨Nzr.heat_aemeasurable S.2.1 hX₀, hX₀.joint.mono fun g hg => continuous_of_joint hg, fun A B hA hB => (Nzr.measurable_setDist hD hA hB).aemeasurable, ae_fin le_rfl hD _ id S.2.1⟩
  have hl := ST.map_eq_normLGFLaw le_rfl hh
  have hl' := ST.map_eq_normLGFLaw le_rfl hh'
  have h2 := conv_map M hh.1.measurable.aemeasurable hl ψ h0 h1 (by filter_upwards [H, ae_heat_pull hX₀ hh.1.measurable.aemeasurable hl hX] with ω h3 h4; simp only [h4]; exact h3)
  rw [← hl'] at h2
  filter_upwards [ae_of_ae_map hh'.1.measurable.aemeasurable h2, ae_heat_pull hX₀ hh'.1.measurable.aemeasurable hl' hX'] with ω h3 h4
  simpa only [h4] using h3

/-- **J20 for the heat kernel.** -/
theorem main_h : Skel.StJ20h := by
  obtain ⟨f, hf, hdir⟩ := (dns_csm (d := 2)).exists_seq
  refine ⟨f, hdir, fun ψ q D hD Ω _ P _ h hh X hX a ha H => ae_all_iff.2 fun i => ?_⟩
  have hψ := pos_of_isLQGMetric hD
  obtain ⟨B, hB⟩ := (hf i).2.exists_bound_of_continuous (f i).continuous
  let g : Space 2 →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (f i) (f i).continuous B hB
  have hg : g.toContinuousMap = f i := rfl
  obtain ⟨P', _, h1, h2, h3⟩ := exists_field_shift le_rfl P hh (f i) (hf i).1 (hf i).2
  have h4 := isHeat_shift h1 hX g (sav (f i))
  rw [hg] at h4
  have h5 := heat_conv hD hh hX h3 h4 (a := fun ε => ENNReal.ofReal (a ε)) (fun ε => (ENNReal.ofReal_pos.2 (ha ε)).ne') (fun _ => ENNReal.ofReal_ne_top) (by simpa only [Skel.ConvAS, lfppDist_nfld hψ (ha _)] using H)
  have hr : ∀ η : ℝ, 0 < η → ∀ᶠ ε in Assembly.smallScales, ∀ x, |heatC g ε x - f i x| ≤ η := fun η hη => heat_rate g ((hf i).2.uniformContinuous_of_continuous (f i).continuous) hη
  filter_upwards [h2.ae_le h5, ae_weyl hD hh] with ω h6 h7
  have e : (fun p => ENNReal.ofReal (Real.exp (ψ * sav (f i))) * D (addFun (h ω) (f i - ContinuousMap.const _ (sav (f i)))) p) = expWeight ψ (f i) (D (h ω)) := funext fun p => by rw [h7, ← expWeight_shift]
  rw [← e]
  refine lsc_perturb ENNReal.ofReal_ne_top (near_shift hψ (fun ε => Skel.nfld ψ (a ε) (X ε ω)) (f i) (heatC g) hr) ?_
  have e1 : ∀ ε, Skel.nfld ψ (a ε) (X ε ω) + (heatC g ε - ContinuousMap.const _ (sav (f i))) = Skel.nfld ψ (a ε) (X ε ω + (heatC g ε - ContinuousMap.const _ (sav (f i)))) := fun ε => by unfold Skel.nfld; abel
  simp only [e1, lfppDist_nfld hψ (ha _)]
  exact h6

end AlmostSureLFPP.Dir
