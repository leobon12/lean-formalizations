import AlmostSureLFPP.AcvHeat
import AlmostSureLFPP.DirMain
import SupercriticalLQGUniqueness.B2.Median.HeatShift

/-!
# D4, third part: weights for the heat kernel cutoff, convergence in probability

`heat_weights`: if `m_ε⁻¹ T_ε → D_h` in probability, `T_ε` the metric of a heat version of `h`, then the same holds, along one subsequence for all `i`, for the weights `e^{ψ f_i}`, `f_0, f_1, …` a dense sequence of functions in `C_c^∞`.
For the compact convolution this is `Dir.main` (J20); for the heat kernel J20 has only the almost sure form. Proof as there: transfer of the event of convergence to the law of `h` (`Dir.epi_map`), Cameron-Martin (`Dir.exists_field_shift`), Weyl scaling (`Dir.ae_weyl`), and `f ∗ p_{ε²/2} → f` uniformly on the plane.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set TopologicalSpace
open PositiveQMetric NonposCharge
open HigherDimLQGMetric (IsNormalizedLGF addFun ofCont normLGFLaw)
open SupercriticalLQGUniqueness (IsHeatSmoothing)
open AlmostSureLFPP.Skel
open scoped ENNReal BoundedContinuousFunction

namespace AlmostSureLFPP.Sqc

/-! ### `f ∗ p_{ε²/2} → f` uniformly -/

theorem unif_heat (f : Space 2 →ᵇ ℝ) (hu : UniformContinuous f) {e : ℕ → Scale} (he : Tendsto (fun n => (e n).1) atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) : ∀ᶠ n in atTop, ∀ x, |heatConv (e n) f x - f x| ≤ η := by
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuous_iff.1 hu (η / 2) (by positivity)
  have hs : (0 : ℝ) < 1 / 2 := by norm_num
  set k : ℂ → ℝ := LQGMetric.heatKernel (1 / 2) 0 with hk
  have k0 : ∀ u, 0 ≤ k u := fun u => by rw [hk]; unfold LQGMetric.heatKernel; positivity
  have ki : Integrable k := LQGMetric.integrable_heatKernel _ hs 0
  have k1 : ∫ u, k u = 1 := LQGMetric.integral_heatKernel _ hs 0
  have kc : Continuous k := Acv.continuous_heatKernel_right _ _
  let S : ℕ → Set ℂ := fun n => {u | δ ≤ (e n).1 * ‖u‖}
  have hS : ∀ n, MeasurableSet (S n) := fun n => (isClosed_le continuous_const (continuous_const.mul continuous_norm)).measurableSet
  have hlim : Tendsto (fun n => ∫ u, (S n).indicator k u) atTop (𝓝 0) := by
    rw [← integral_zero ℂ ℝ (μ := volume)]
    refine tendsto_integral_of_dominated_convergence k (fun n => (ki.indicator (hS n)).aestronglyMeasurable) ki (fun n => ae_of_all _ fun u => ?_) (ae_of_all _ fun u => ?_)
    · rw [Real.norm_of_nonneg (indicator_nonneg (fun u _ => k0 u) u)]; exact indicator_le_self' (fun u _ => k0 u) u
    · have h2 : Tendsto (fun n => (e n).1 * ‖u‖) atTop (𝓝 0) := by simpa using he.mul_const ‖u‖
      exact tendsto_const_nhds.congr' ((h2.eventually (gt_mem_nhds hδ)).mono fun n hn => (indicator_of_notMem (show u ∉ S n from fun h => absurd hn (not_lt.2 h)) k).symm)
  have hB : 0 < 4 * ‖f‖ + 1 := by positivity
  filter_upwards [hlim.eventually (gt_mem_nhds (show 0 < η / (4 * ‖f‖ + 1) by positivity))] with n hn x
  have hi : Integrable fun u => k u * f (x + (e n).1 • planeIso u) :=
    ki.mul_bdd (c := ‖f‖) (f.continuous.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun u => f.norm_coe_le_norm _)
  have h2 : heatConv (e n) f x - f x = ∫ u, k u * (f (x + (e n).1 • planeIso u) - f x) := by
    rw [← Acv.heatExt_eq]
    simp only [mul_sub]
    rw [integral_sub hi (ki.mul_const _), integral_mul_const, k1, one_mul]; rfl
  rw [h2]
  have h3 : ∀ u, ‖k u * (f (x + (e n).1 • planeIso u) - f x)‖ ≤ k u * (η / 2) + (S n).indicator k u * (2 * ‖f‖) := fun u => by
    rw [norm_mul, Real.norm_of_nonneg (k0 u)]
    by_cases hu : u ∈ S n
    · rw [indicator_of_mem hu, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (k0 u)
      have := (norm_sub_le (f (x + (e n).1 • planeIso u)) (f x)).trans (add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _))
      linarith
    · rw [indicator_of_notMem hu, zero_mul, add_zero]
      refine mul_le_mul_of_nonneg_left (le_of_lt ?_) (k0 u)
      refine h1 (a := x + (e n).1 • planeIso u) (b := x) ?_
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (e n).2.le, planeIso.norm_map]
      exact not_le.1 hu
  have h4 : ‖∫ u, k u * (f (x + (e n).1 • planeIso u) - f x)‖ ≤ ∫ u, (k u * (η / 2) + (S n).indicator k u * (2 * ‖f‖)) :=
    norm_integral_le_of_norm_le ((ki.mul_const (η / 2)).add ((ki.indicator (hS n)).mul_const (2 * ‖f‖))) (ae_of_all _ h3)
  rw [integral_add (ki.mul_const _) ((ki.indicator (hS n)).mul_const _), integral_mul_const, integral_mul_const, k1, one_mul, Real.norm_eq_abs] at h4
  have h5 : (∫ u, (S n).indicator k u) * (2 * ‖f‖) ≤ η / 2 := by
    have h6 := (lt_div_iff₀ hB).1 hn
    have h7 : 0 ≤ ∫ u, (S n).indicator k u := integral_nonneg fun u => indicator_nonneg (fun u _ => k0 u) u
    nlinarith
  linarith

/-! ### Heat versions -/

/-- the clause of the definition for one `ε` -/
abbrev HV {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Distribution 2) (ε : Scale) (Y : Ω → C(Space 2, ℝ)) : Prop :=
  IsHeatSmoothing P (fun ω => toPlane (h ω)) ⟨ε.1, ε.2⟩ fun ω => (Y ω).comp ⟨planeIso, planeIso.continuous⟩

/-- a heat version of `h` is, almost surely, the same function of `h` on every probability space -/
theorem version_eq {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → Distribution 2} (hh : IsNormalizedLGF h P) {ε : Scale} {Y₀ : Distribution 2 → C(Space 2, ℝ)} (h0 : HV (normLGFLaw 2) id ε Y₀) {Y : Ω → C(Space 2, ℝ)} (hY : HV P h ε Y) :
    ∀ᵐ ω ∂P, Y₀ (h ω) = Y ω := by
  have hm : P.map h = normLGFLaw 2 := ST.map_eq_normLGFLaw le_rfl hh
  have h1 : ∀ n : ℕ, ∀ᵐ ω ∂P, Y₀ (h ω) (planeIso (denseSeq ℂ n)) = Y ω (planeIso (denseSeq ℂ n)) := fun n => by
    have h2 := h0 (denseSeq ℂ n)
    rw [← hm] at h2
    filter_upwards [ae_of_ae_map hh.1.measurable.aemeasurable h2, hY (denseSeq ℂ n)] with ω h3 h4
    exact tendsto_nhds_unique h3 h4
  filter_upwards [ae_all_iff.2 h1] with ω hω
  have h5 : (fun z : ℂ => Y₀ (h ω) (planeIso z)) = fun z => Y ω (planeIso z) :=
    Continuous.ext_on (denseRange_denseSeq ℂ) ((Y₀ (h ω)).continuous.comp planeIso.continuous) ((Y ω).continuous.comp planeIso.continuous) (by rintro _ ⟨n, rfl⟩; exact hω n)
  ext x
  have := congrFun h5 (planeIso.symm x)
  simpa only [planeIso.apply_symm_apply] using this

/-- the heat version of `h + F`, `F` bounded and continuous -/
theorem version_add {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) {h : Ω → Distribution 2} {ε : Scale} {Y : Ω → C(Space 2, ℝ)} (hY : HV P h ε Y) (F : Space 2 →ᵇ ℝ) :
    ∃ G : C(Space 2, ℝ), (∀ x, G x = heatConv ε F x) ∧ HV P (fun ω => addFun (h ω) F.toContinuousMap) ε fun ω => Y ω + G := by
  let F' : C(ℂ, ℝ) := F.toContinuousMap.comp ⟨planeIso, planeIso.continuous⟩
  have hM : ∀ z, |F' z| ≤ ‖F‖ := fun z => F.norm_coe_le_norm _
  have h1 := SupercriticalLQGUniqueness.B2.Median.isHeatSmoothing_addFun P _ ⟨ε.1, ε.2⟩ _ hY F' ‖F‖ hM
  let g : C(ℂ, ℝ) := LQGMetric.LFPP.mollCont ε.1 (ne_of_gt ε.2) F' ‖F‖ hM
  refine ⟨g.comp ⟨planeIso.symm, planeIso.symm.continuous⟩, fun x => ?_, fun z => ?_⟩
  · change LQGMetric.heatMollify ε.1 (LQGMetric.ofCont F') (planeIso.symm x) = _
    rw [LQGMetric.heatMollify_ofCont F' ‖F‖ hM ε.1 (ne_of_gt ε.2)]
    exact integral_congr_ae (ae_of_all _ fun w => mul_comm _ _)
  · filter_upwards [h1 z] with ω hω
    rw [Dir.toPlane_addFun]
    have e : ((Y ω + g.comp ⟨planeIso.symm, planeIso.symm.continuous⟩).comp ⟨planeIso, planeIso.continuous⟩ : C(ℂ, ℝ)) z = ((Y ω).comp ⟨planeIso, planeIso.continuous⟩ + g : C(ℂ, ℝ)) z := by
      change Y ω (planeIso z) + g (planeIso.symm (planeIso z)) = Y ω (planeIso z) + g z
      rw [planeIso.symm_apply_apply]
    rw [e]; exact hω

/-! ### The weights -/

/-- **the weights for the heat kernel, along a subsequence** -/
theorem heat_weights {ψ q : ℝ} {D : Distribution 2 → LSCMetric (Space 2)} (hD : IsLQGMetric ψ q D) {f : ℕ → C(Space 2, ℝ)} (hf : ∀ i, f i ∈ Dir.Csm 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution 2) (hh : IsNormalizedLGF h P)
    {X : Scale → Ω → C(Space 2, ℝ)} (hX : IsHeatConvolution P h X) {m : Scale → ℝ} (hm : ∀ ε, 0 < m ε) (H : ConvP P ψ m X fun ω => D (h ω)) (ε : ℕ → Scale) (hε : Tendsto ε atTop Assembly.smallScales) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ ω ∂P, ∀ i, Assembly.EpiConverges (fun n p => lfppDist ψ (nfld ψ (m (ε (s n))) (X (ε (s n)) ω) + f i : C(Space 2, ℝ)) p) (expWeight ψ (f i) (D (h ω))) := by
  have hψ := Dir.pos_of_isLQGMetric hD
  obtain ⟨hμ, hid, -⟩ := HigherDimLQGMetric.normLGFLaw_spec 2 le_rfl
  obtain ⟨X₀, hX₀⟩ := Nzr.exists_isHeatConvolution (normLGFLaw 2) id hid
  have M : Dir.Mdl (normLGFLaw 2) X₀ D := ⟨Nzr.heat_aemeasurable hid hX₀, hX₀.joint.mono fun g hg => Dir.continuous_of_joint hg,
    fun A B hA hB => (Nzr.measurable_setDist hD hA hB).aemeasurable, Dir.ae_fin le_rfl hD (normLGFLaw 2) id hid⟩
  have h0 : ∀ ε, ENNReal.ofReal (m ε) ≠ 0 := fun ε => (ENNReal.ofReal_pos.2 (hm ε)).ne'
  obtain ⟨s, hs, H⟩ := H ε hε
  have hsε : Tendsto (fun n => (ε (s n)).1) atTop (𝓝 0) := ST.tendsto_smallScales.1 (hε.comp hs.tendsto_atTop)
  -- the convergence for the law
  have H0 : ∀ᵐ g ∂normLGFLaw 2, Assembly.EpiConverges (fun n p => (ENNReal.ofReal (m (ε (s n))))⁻¹ * lfppDist ψ (X₀ (ε (s n)) g) p) (D g) := by
    refine Dir.epi_map M hh.1.measurable.aemeasurable (ST.map_eq_normLGFLaw le_rfl hh) ψ (fun n => h0 (ε (s n))) (fun _ => ENNReal.ofReal_ne_top) (fun n => ε (s n)) ?_
    filter_upwards [H, ae_all_iff.2 fun n => version_eq P hh (hX₀.version (ε (s n))) (hX.version (ε (s n)))] with ω h1 h2
    simp only [h2, ← ENNReal.ofReal_inv_of_pos (hm _)]; exact h1
  refine ⟨s, hs, ae_all_iff.2 fun i => ?_⟩
  obtain ⟨hfs, hfc⟩ := hf i
  set c := Dir.sav (f i) with hc
  -- `F = f_i - c`, bounded and uniformly continuous
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous (f i).continuous
  let F : Space 2 →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => f i x - c) ((f i).continuous.sub continuous_const) (B + ‖c‖) fun x => (norm_sub_le _ _).trans (add_le_add_left (hB x) _)
  have hF : F.toContinuousMap = f i - ContinuousMap.const _ c := rfl
  have hFu : UniformContinuous F := (hfc.uniformContinuous_of_continuous (f i).continuous).sub uniformContinuous_const
  obtain ⟨P', _, h1, h2, h3⟩ := Dir.exists_field_shift le_rfl P hh (f i) hfs hfc
  choose G hG hGv using fun n => version_add P (hX.version (ε (s n))) F
  have h4 : ∀ᵐ ω ∂P', ∀ n, X₀ (ε (s n)) (addFun (h ω) (f i - ContinuousMap.const _ c)) = X (ε (s n)) ω + G n :=
    ae_all_iff.2 fun n => version_eq P' h3 (hX₀.version (ε (s n))) fun z => h1.ae_le (hGv n z)
  rw [← ST.map_eq_normLGFLaw le_rfl h3] at H0
  filter_upwards [h2.ae_le h4, h2.ae_le (ae_of_ae_map h3.1.measurable.aemeasurable H0), Dir.ae_weyl hD hh] with ω h5 h6 h7
  have h8 : (fun p => ENNReal.ofReal (Real.exp (ψ * c)) * D (addFun (h ω) (f i - ContinuousMap.const _ c)) p) = expWeight ψ (f i) (D (h ω)) := funext fun p => by rw [h7, ← Dir.expWeight_shift]
  rw [← h8]
  let g : ℕ → C(Space 2, ℝ) := fun n => G n + ContinuousMap.const _ c
  have hg : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ x, |g n x - f i x| ≤ η := fun η hη => by
    filter_upwards [unif_heat F hFu hsε hη] with n hn x
    have e : g n x - f i x = heatConv (ε (s n)) F x - F x := by
      change G n x + c - f i x = _ - (f i x - c); rw [hG]; ring
    rw [e]; exact hn x
  refine Dir.epi_perturb ENNReal.ofReal_ne_top (Dir.near_shift hψ (fun n => nfld ψ (m (ε (s n))) (X (ε (s n)) ω)) (f i) g hg) ?_
  have e : ∀ n, nfld ψ (m (ε (s n))) (X (ε (s n)) ω) + (g n - ContinuousMap.const _ c) = nfld ψ (m (ε (s n))) (X₀ (ε (s n)) (addFun (h ω) (f i - ContinuousMap.const _ c))) := fun n => by
    rw [h5 n]; change _ + (G n + _ - _) = _; unfold nfld; abel
  simp only [e, Dir.lfppDist_nfld hψ (hm _)]; exact h6

end AlmostSureLFPP.Sqc
