import AlmostSureLFPP.UpcPair
import AlmostSureLFPP.SlfZoom
import PositiveQMetric.S12.FineLocality
import PositiveQMetric.Prelim.E21StationaryPointVariance

/-!
# The decomposition for the white noise, `d ≥ 3`

By the zoom (`Slf.exists_zoom`) it is enough to look at the scale one: there `h ∗ κ = H_{0,∞} ∗ κ + G ∗ κ`, the first summand is a stationary Gaussian field with finite range, and it is independent of the second one up to constants.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox)
open HigherDimLQGMetric (IsNormalizedLGF ofCont affineComp addConst addFun)
open AlmostSureLFPP.Skel
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Upc
variable {d : ℕ}

section
variable [NeZero d] {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- `H_{0,∞} ∗ κ` -/
def fineV (S : Setup K P) (κ : Mollifier d) (ω : Ω) : C(Space d, ℝ) := mollifiedField κ (dyadicScale 0) (S.Hfine ω)

theorem fineV_ae (S : Setup K P) (κ : Mollifier d) (x : Space d) : (fun ω => fineV S κ ω x) =ᵐ[P] S.W (fineVector K ⟨1, zero_lt_one⟩ (mollifierTest κ (dyadicScale 0) x)) :=
  S.fine.ae_pairing _

theorem measurable_fineV (S : Setup K P) (κ : Mollifier d) : Measurable (fineV S κ) := (measurable_mollifiedField κ _).comp S.fine.measurable

theorem fineV_gauss (S : Setup K P) (κ : Mollifier d) : IsCGauss P (fineV S κ) :=
  ⟨measurable_fineV S κ, isGaussianProcess_stationaryField S.whiteNoise K S.fine κ 0, fun x => (integral_congr_ae (fineV_ae S κ x)).trans (S.whiteNoise.integral_eq_zero _)⟩

theorem fineV_cov (S : Setup K P) (κ : Mollifier d) (x y : Space d) : ∫ ω, fineV S κ ω x * fineV S κ ω y ∂P =
    inner ℝ (fineVector K ⟨1, zero_lt_one⟩ (mollifierTest κ (dyadicScale 0) x)) (fineVector K ⟨1, zero_lt_one⟩ (mollifierTest κ (dyadicScale 0) y)) := by
  have := S.whiteNoise.isProbabilityMeasure
  have h1 := S.whiteNoise.cov_eq (fineVector K ⟨1, zero_lt_one⟩ (mollifierTest κ (dyadicScale 0) x)) (fineVector K ⟨1, zero_lt_one⟩ (mollifierTest κ (dyadicScale 0) y))
  rw [covariance_eq_sub (S.whiteNoise.memLp _ 2 ENNReal.ofNat_ne_top) (S.whiteNoise.memLp _ 2 ENNReal.ofNat_ne_top), S.whiteNoise.integral_eq_zero, zero_mul, sub_zero] at h1
  rw [← h1]
  refine integral_congr_ae ?_
  filter_upwards [fineV_ae S κ x, fineV_ae S κ y] with ω h2 h3
  simp only [h2, h3, Pi.mul_apply]

/-- the law of the micro-noise does not depend on the white noise -/
theorem fineV_law {Ω₁ : Type} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} (S : Setup K P) (S₁ : Setup K P₁) (κ : Mollifier d) : P.map (fineV S κ) = P₁.map (fineV S₁ κ) := by
  have := S.whiteNoise.isProbabilityMeasure
  have := S₁.whiteNoise.isProbabilityMeasure
  exact Spc.law_unique (fineV_gauss S κ) (fineV_gauss S₁ κ) fun x y => by rw [fineV_cov, fineV_cov]

theorem exists_micro (K : NoiseKernel d) (κ : Mollifier d) : ∃ σ : ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), Micro P (fineV S κ) σ := by
  obtain ⟨C, hC, hvar⟩ := stationary_point_variance K κ
  refine ⟨√C, fun {Ω} _ {P} S => ⟨fineV_gauss S κ, fun x => ?_, fun γ hγ => ?_⟩⟩
  · have h1 := hvar 0 x
    simp only [NNReal.coe_zero, zero_mul, sub_zero] at h1
    have h2 := fineV_cov S κ x x
    simp only [← sq] at h2
    rw [h2, real_inner_self_eq_norm_sq, Real.sq_sqrt hC.le]
    exact (le_abs_self _).trans h1
  · obtain ⟨R, hR0, hR⟩ := K.2.exists_radius
    obtain ⟨r, hr⟩ := κ.1.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : Space d)
    have hr' : ∀ z ∈ tsupport (κ.1 : Space d → ℝ), ‖z‖ ≤ |r| := fun z hz => (mem_closedBall_zero_iff.1 (hr hz)).trans (le_abs_self r)
    set δ : ℝ := |r| + 1 with hδ
    have hcut : (dyadicScale 0).1 * |r| < δ := by simp [dyadicScale, hδ]
    refine ⟨2 * (R + δ), by positivity, fun x y hxy => ?_⟩
    have hx := fine_mollifierVector_supported K ⟨1, zero_lt_one⟩ (dyadicScale 0) κ (R := R) (fun v hv => hR v hv) hr' hcut (B := {x}) (mem_singleton x)
    have hy := fine_mollifierVector_supported K ⟨1, zero_lt_one⟩ (dyadicScale 0) κ (R := R) (fun v hv => hR v hv) hr' hcut (B := {y}) (mem_singleton y)
    rw [fineV_cov, HigherDimLQGMetric.inner_eq_zero_of_mem_wnsNoiseSpace ?_ hx hy, abs_zero]
    · exact hγ.le
    · rw [Metric.thickening_singleton, Metric.thickening_singleton]
      refine Metric.ball_disjoint_ball ?_
      by_contra h
      refine hxy fun i => ?_
      have h1 := EuclideanSpace.norm_eq (y - x)
      have h2 : |y i - x i| ≤ ‖y - x‖ := by simpa using PiLp.norm_apply_le (y - x) i
      refine h2.trans ?_
      rw [← dist_eq_norm, dist_comm]
      simp only [mul_one] at h
      linarith [not_le.1 h]

/-- the coarse part and the fine part are independent -/
theorem indep_fine_coarse (S : Setup K P) : IndepFun S.Hfine S.g P := by
  have h := independent_fine_coarse S.whiteNoise S.fine S.coarse
  rw [IndepFun_iff_Indep] at h ⊢
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right h ?_) ?_
  · rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
    refine iSup_le fun x => ?_
    rintro _ ⟨_, ⟨T, hT, rfl⟩, rfl⟩
    exact ⟨(fun g : Space d → ℝ => g x) ⁻¹' T, measurable_pi_apply x hT, rfl⟩
  · rintro _ ⟨T, ⟨T', hT', rfl⟩, rfl⟩
    exact ⟨T', hT', rfl⟩

/-- the sharp field at the scale one -/
theorem hcut_one (S : Setup K P) (ω : Ω) : S.hcut .sphere (dep 0).1 ω = S.g ω + ContinuousMap.const _ (-S.pinConst .sphere ω) := by
  have h1 : cutT (dep 0).1 = 0 := by
    have := cutT_two_rpow 0
    simpa [dep] using this
  ext x
  change S.sharp (cutT (dep 0).1) ω x + (S.g ω x - S.pinConst .sphere ω) = S.g ω x + -S.pinConst .sphere ω
  rw [h1]
  change S.H 0 0 x ω + _ = _
  rw [S.band_self]; ring

omit [NeZero d] in
theorem mollifiedField_add (κ : Mollifier d) (ε : Scale) (g : Distribution d) (f : C(Space d, ℝ)) : mollifiedField κ ε (addFun g f) = mollifiedField κ ε g + mollifiedField κ ε (ofCont f) := rfl

theorem dep_zero_eq : dep 0 = dyadicScale 0 := Subtype.ext (by simp [dep, dyadicScale])

end

/-- glue two fields at the scale `2^{-w}` -/
def glue (w : ℝ) (p : C(Space d, ℝ) × C(Space d, ℝ)) : C(Space d, ℝ) := pin0 (dil ((2 : ℝ) ^ w) (p.1 + p.2))

theorem measurable_glue (w : ℝ) : Measurable (glue (d := d) w) := by
  refine measurable_pin0.comp ((measurable_dil _).comp (ContinuousMap.measurable_iff_eval.2 fun x => ?_))
  exact ((measurable_eval x).comp measurable_fst).add ((measurable_eval x).comp measurable_snd)

theorem dil_two (w : ℝ) (X : C(Space d, ℝ)) : dil ((2 : ℝ) ^ w) (dil ((2 : ℝ) ^ (-w)) X) = X := by
  ext x
  rw [dil_apply, dil_apply, smul_smul, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, one_smul]

/-- the picture at the scale `2^{-w}` -/
theorem zoom_split [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (hd : 3 ≤ d) (K : NoiseKernel d) (S : Setup K P) (hS : HasJointSharpField S) (κ : Mollifier d) {w : ℝ} (hw : 0 ≤ w) : ∃ S₁ : Setup K P, ∀ᵐ ω ∂P, ∃ c : ℝ,
    dil ((2 : ℝ) ^ (-w)) (mollifiedField κ (dep w) (S.hp .sphere ω)) = fineV S₁ κ ω + mollifiedField κ (dep 0) (ofCont (S₁.g ω)) + ContinuousMap.const _ c ∧
    dil ((2 : ℝ) ^ (-w)) (mollifiedField κ (dep w) (ofCont (S.hcut .sphere (dep w).1 ω))) = mollifiedField κ (dep 0) (ofCont (S₁.g ω)) + ContinuousMap.const _ c := by
  obtain ⟨W₁, hk, h1, h2⟩ := Slf.exists_zoom (by omega) (World.noise hd K S hS) 0 (dep w)
  obtain ⟨r, hr⟩ := κ.1.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : Space d)
  have h3 := h2 (some κ) r hr (dep 0) (.inr ⟨by simp [dep], by simp only [dep, neg_zero, Real.rpow_zero, mul_one]; exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)⟩)
  have he : (⟨(dep w).1 * (dep 0).1, mul_pos (dep w).2 (dep 0).2⟩ : Scale) = dep w := Subtype.ext (by simp [dep])
  rw [he] at h3
  cases W₁ with
  | field _ _ => cases hk
  | noise hd' K₁ S₁ hS₁ =>
    obtain rfl : K₁ = K := by simpa [World.ker] using hk
    refine ⟨S₁, ?_⟩
    filter_upwards [h1, h3] with ω h1 h3
    refine ⟨HigherDimLQGMetric.sphereAvg (S.hp .sphere ω) (dep w).1 0 - S₁.pinConst .sphere ω, ?_, ?_⟩
    · ext x
      have h4 := Slf.mollifiedField_zoom κ (dep w) (dep 0) 0 h1 x
      rw [he] at h4
      have h5 : dil ((2 : ℝ) ^ (-w)) (mollifiedField κ (dep w) (S.hp .sphere ω)) x = mollifiedField κ (dep w) (S.hp .sphere ω) (0 + (dep w).1 • x) := by rw [zero_add]; rfl
      rw [h5]
      refine h4.trans ?_
      have h6 : S₁.hp .sphere ω = addFun (S₁.Hfine ω) (S₁.g ω + ContinuousMap.const _ (-S₁.pinConst .sphere ω)) := rfl
      change mollifiedField κ (dep 0) (S₁.hp .sphere ω) x + _ = _
      rw [h6, mollifiedField_add, HigherDimLQGMetric.ofCont_add]
      have h7 := Dir.mollify_const κ (dep 0) (-S₁.pinConst .sphere ω) x
      simp only [ContinuousMap.add_apply, ContinuousMap.const_apply, fineV, ← dep_zero_eq]
      change _ + (mollify κ (dep 0) (ofCont (S₁.g ω)) x + mollify κ (dep 0) (ofCont (ContinuousMap.const _ (-S₁.pinConst .sphere ω))) x) + _ = _ + mollify κ (dep 0) (ofCont (S₁.g ω)) x + _
      rw [h7]
      change _ + (_ + _) + HigherDimLQGMetric.sphereAvg (S.hp .sphere ω) (dep w).1 0 = _
      ring
    · ext x
      have h4 := h3 x
      rw [zero_add] at h4
      refine h4.trans ?_
      change mollifiedField κ (dep 0) (ofCont (S₁.hcut .sphere (dep 0).1 ω)) x + HigherDimLQGMetric.sphereAvg (S.hp .sphere ω) (dep w).1 0 = _
      rw [hcut_one, HigherDimLQGMetric.ofCont_add]
      have h7 := Dir.mollify_const κ (dep 0) (-S₁.pinConst .sphere ω) x
      change (mollify κ (dep 0) (ofCont (S₁.g ω)) x + mollify κ (dep 0) (ofCont (ContinuousMap.const _ (-S₁.pinConst .sphere ω))) x) + _ = mollify κ (dep 0) (ofCont (S₁.g ω)) x + _
      rw [h7]
      simp only [ContinuousMap.const_apply]
      ring

theorem add_const_glue (w c : ℝ) (A B X : C(Space d, ℝ)) (h : dil ((2 : ℝ) ^ (-w)) X = A + B + ContinuousMap.const _ c) : X = dil ((2 : ℝ) ^ w) (A + B) + ContinuousMap.const _ c := by
  rw [← dil_two w X, h]; rfl

theorem measurable_cut [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (W : World (d := d) P) (κ : Mollifier d) (ε : Scale) : Measurable (W.cut (some κ) ε) := by
  cases W with
  | field h hh => exact (measurable_mollifiedField κ ε).comp hh.1.measurable
  | noise hd K S hS =>
    refine (measurable_mollifiedField κ ε).comp (HigherDimLQGMetric.measurable_ofCont.comp ?_)
    exact (S.measurable_sharp _).add (S.measurable_g.sub (ContinuousMap.measurable_iff_eval.2 fun _ => (Pinning.sphere).measurable_value.comp S.measurable_fineCoarseSum))

/-- **the decomposition for the white noise** -/
theorem dec_noise [NeZero d] {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] (hd : 3 ≤ d) (K : NoiseKernel d) (S : Setup K P') (hS : HasJointSharpField S) (k : ℝ) (ϱ : Mollifier d) :
    Dec (World.noise hd K S hS) (some (resc k ϱ)) k ϱ := by
  set κ := resc k ϱ with hκ
  obtain ⟨σ, hσ⟩ := exists_micro K κ
  refine ⟨Ω', _, P', inferInstance, fineV S κ, σ, hσ S, fun w hw Ω _ P _ h hh => ?_, measurable_cut _ κ, fun φ w hw => ?_⟩
  · obtain ⟨S₁, hS₁⟩ := zoom_split hd K S hS κ hw
    set B : Ω' → C(Space d, ℝ) := fun ω => mollifiedField κ (dep 0) (ofCont (S₁.g ω)) with hB
    have hBm : Measurable B := (measurable_mollifiedField κ _).comp (HigherDimLQGMetric.measurable_ofCont.comp S₁.measurable_g)
    have hV := measurable_fineV S κ
    have hV₁ := measurable_fineV S₁ κ
    have hm : Measurable fun g : Distribution d => pin0 (mollifiedField ϱ (dep (w + k)) g) := measurable_pin0.comp (measurable_mollifiedField ϱ _)
    have e1 : P.map (fun ω => pin0 (mollifiedField ϱ (dep (w + k)) (h ω))) = P'.map (fun ω => pin0 (mollifiedField κ (dep w) (S.hp .sphere ω))) := by
      have h1 : IsNormalizedLGF (S.hp .sphere) P' := S.isNormalizedLGF_h hd
      have h2 := ST.map_eq_normLGFLaw (by omega) hh
      rw [← ST.map_eq_normLGFLaw (by omega) h1] at h2
      have h3 := congrArg (fun μ => Measure.map (fun g : Distribution d => pin0 (mollifiedField ϱ (dep (w + k)) g)) μ) h2
      simp only [Measure.map_map hm hh.1.measurable, Measure.map_map hm h1.1.measurable] at h3
      refine h3.trans (congrArg (fun f => P'.map f) (funext fun ω => ?_))
      simp only [Function.comp, hκ, field_resc]
    have e2 : P'.map (fun ω => pin0 (mollifiedField κ (dep w) (S.hp .sphere ω))) = (P'.map fun ω => (B ω, fineV S₁ κ ω)).map (glue w) := by
      rw [Measure.map_map (measurable_glue w) (hBm.prodMk hV₁)]
      refine Measure.map_congr (hS₁.mono fun ω ⟨c, h1, _⟩ => ?_)
      simp only [Function.comp, glue]
      rw [add_const_glue w c _ _ _ h1, pin0_add_const, add_comm]
    have e3 : (P'.prod P').map (fun p => pin0 ((World.noise hd K S hS).cut (some κ) (dep w) p.1 + dil ((2 : ℝ) ^ w) (fineV S κ p.2))) = ((P'.map B).prod (P'.map (fineV S κ))).map (glue w) := by
      rw [Measure.map_prod_map _ _ hBm hV, Measure.map_map (measurable_glue w) (hBm.prodMap hV)]
      have hS₂ : ∀ᵐ p ∂(P'.prod P'), ∃ c : ℝ, dil ((2 : ℝ) ^ (-w)) (mollifiedField κ (dep w) (ofCont (S.hcut .sphere (dep w).1 p.1))) = B p.1 + ContinuousMap.const _ c :=
        (Measure.quasiMeasurePreserving_fst (μ := P') (ν := P')).ae (hS₁.mono fun ω h => h.imp fun c hc => hc.2)
      refine Measure.map_congr (hS₂.mono fun p ⟨c, h2⟩ => ?_)
      simp only [Function.comp, glue, Prod.map]
      change pin0 (mollifiedField κ (dep w) (ofCont (S.hcut .sphere (dep w).1 p.1)) + _) = _
      rw [← dil_two w (mollifiedField κ (dep w) (ofCont (S.hcut .sphere (dep w).1 p.1))), h2]
      ext x
      simp only [pin0_apply, ContinuousMap.add_apply, dil_apply, ContinuousMap.const_apply]
      ring
    have hind : IndepFun B (fineV S₁ κ) P' := by
      have h1 := (indep_fine_coarse S₁).symm
      exact h1.comp (φ := fun g : C(Space d, ℝ) => mollifiedField κ (dep 0) (ofCont g)) (ψ := fun g => mollifiedField κ (dyadicScale 0) g) ((measurable_mollifiedField κ _).comp HigherDimLQGMetric.measurable_ofCont) (measurable_mollifiedField κ _)
    rw [e1, e2, e3, (indepFun_iff_map_prod_eq_prod_map_map hBm.aemeasurable hV₁.aemeasurable).1 hind, fineV_law S₁ S κ]
  · set X : ℕ → Ω' → C(Space d, ℝ) := fun n ω => mollifiedField κ (dep (w n)) (S.hp .sphere ω) - (World.noise hd K S hS).cut (some κ) (dep (w n)) ω with hXdef
    have hhm : Measurable (S.hp .sphere) := (S.isNormalizedLGF_h hd).1.measurable
    have hX : ∀ᶠ n in atTop, Measurable (X n) ∧ P'.map (X n) = P'.map fun ω => dil ((2 : ℝ) ^ (w n)) (fineV S κ ω) := by
      filter_upwards [hw.eventually_ge_atTop 0] with n hn
      refine ⟨((measurable_mollifiedField κ _).comp hhm).sub (measurable_cut _ κ _), ?_⟩
      obtain ⟨S₁, hS₁⟩ := zoom_split hd K S hS κ hn
      have h1 : P'.map (X n) = P'.map fun ω => dil ((2 : ℝ) ^ (w n)) (fineV S₁ κ ω) := by
        refine Measure.map_congr (hS₁.mono fun ω ⟨c, h1, h2⟩ => ?_)
        change mollifiedField κ (dep (w n)) (S.hp .sphere ω) - mollifiedField κ (dep (w n)) (ofCont (S.hcut .sphere (dep (w n)).1 ω)) = _
        rw [← dil_two (w n) (mollifiedField κ (dep (w n)) (S.hp .sphere ω)), h1, ← dil_two (w n) (mollifiedField κ (dep (w n)) (ofCont (S.hcut .sphere (dep (w n)).1 ω))), h2]
        ext x
        simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply, dil_apply, ContinuousMap.const_apply]
        ring
      have h2 := congrArg (Measure.map (dil ((2 : ℝ) ^ (w n)))) (fineV_law S₁ S κ)
      rw [Measure.map_map (measurable_dil _) (measurable_fineV S₁ κ), Measure.map_map (measurable_dil _) (measurable_fineV S κ)] at h2
      exact h1.trans h2
    have h1 := (hσ S).pair_small φ (tendsto_two_rpow hw) hX
    have h2 : ∀ᵐ ω ∂P', Tendsto (fun n => ∫ x, φ x * mollify κ (dep (w n)) (S.hp .sphere ω) x) atTop (𝓝 (S.hp .sphere ω φ)) := Eventually.of_forall fun ω => tendsto_pair κ _ φ (tendsto_dep hw)
    have hmφ : Measurable fun f : C(Space d, ℝ) => ∫ x, φ x * f x := by
      have : Measurable fun q : C(Space d, ℝ) × Space d => φ q.2 * q.1 q.2 := (φ.continuous.measurable.comp measurable_snd).mul (continuous_eval.measurable)
      exact this.stronglyMeasurable.integral_prod_right'.measurable
    have h3 := tendstoInMeasure_of_tendsto_ae (fun n => (hmφ.comp ((measurable_mollifiedField κ (dep (w n))).comp hhm)).aestronglyMeasurable) h2
    have h4 := tendstoInMeasure_add h3 (tendstoInMeasure_const_mul h1 (-1))
    refine h4.congr' (Eventually.of_forall fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun ω => by simp only [mul_zero, add_zero]; rfl)
    have hi : ∀ f : C(Space d, ℝ), Integrable fun x => φ x * f x := fun f => (φ.continuous.mul f.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right
    change (∫ x, φ x * mollifiedField κ (dep (w n)) (S.hp .sphere ω) x) + -1 * (∫ x, φ x * X n ω x) = _
    rw [neg_one_mul, ← sub_eq_add_neg, ← integral_sub (hi _) (hi _)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hXdef, ContinuousMap.sub_apply]
    ring

end AlmostSureLFPP.Upc
