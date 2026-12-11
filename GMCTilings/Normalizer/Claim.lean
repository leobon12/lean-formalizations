import GMCTilings.Normalizer.Passage

/-!
# Proposition 4.4, Steps 2 and 3: the comparison, for fixed `z`

`rootW_map_le`: by the mapping theorem and Lemma 4.G, the expectation of the local functional at the zoom is at most the integrand of (4.f).

`coneW_zoom_le`: when the zoom radius is small, the local functional of `𝔊_{b + f_z(z)}` is at most `e^{αε}` times the integrand of (4.f) at level `m = e^{γb}`, up to the error `𝔈`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace GMCTilings.Normalizer

open HigherDimLQGMetric BouRabeeGwynne GMCTilings.Voronoi GMCTilings.Poisson
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The mapping theorem for the law of `(N.map T)` on `B`. -/
theorem lintegral_pppLaw_map_restrict {M : Config (Euc d)} [IsFiniteMeasure M] {T : Euc d → Euc d} (hT : Measurable T) {B : Set (Euc d)} (hB : MeasurableSet B)
    {Φ : Config (Euc d) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ N, Φ N ∂pppLaw ((M.map T).restrict B) = ∫⁻ N, Φ ((N.map T).restrict B) ∂pppLaw M := by
  have hP := isPoissonLaw_pppLaw M
  have h1 := (hP.map hT).restrict hB
  have huniq := (GMCTilings.Poisson.pppLaw_spec ((M.map T).restrict B)).2 _ h1
  rw [← huniq, lintegral_map hΦ (measurable_config_restrict hB)]
  exact lintegral_map (f := fun N : Config (Euc d) => Φ (N.restrict B : Config (Euc d))) (hΦ.comp (measurable_config_restrict hB)) (measurable_config_map hT)

/-- **Lemma 4.G**, for the expectations. -/
theorem rootW_map_le {γ : ℝ} (hγ : InRange d γ) {r R m : ℝ} (A : ℝ≥0∞) (hr : 0 < r) (hR : 0 < R) (hm : 0 < m) (z : Euc d) (g : DistRd d)
    (hsubD : ∀ x, simT r z x ∈ closedBall (0 : Euc d) (R / 4) → x ∈ D0 d) :
    rootW R A (((lamM γ m g).map (simT r z)).restrict (closedBall 0 R))
        ((ENNReal.ofReal (m ^ theta d γ * r ^ (2 - (d : ℝ))) • (gmc (alpha d γ) g).map (simT r z)).restrict (closedBall 0 R)) ≤
      rootFz d γ m A g z := by
  have hd2 : 2 ≤ d := by have := hγ.three_le; omega
  have hBm : MeasurableSet (closedBall (0 : Euc d) R) := measurableSet_closedBall
  have := isLocallyFiniteMeasure_gmc (alpha d γ) g
  unfold rootW rootFz
  rw [lintegral_pppLaw_map_restrict (measurable_simT r z) hBm (measurable_rootW_integrand R A _)]
  have hP := isPoissonLaw_pppLaw (lamM γ m g)
  have hae : ∀ᵐ N ∂pppLaw (lamM γ m g), IsPointMeasure (N : Config (Euc d)) := by
    rw [hP.eq_finiteLaw]
    exact ae_finiteLaw_isPointMeasure _
  refine lintegral_mono_ae ?_
  filter_upwards [hae] with N hN
  refine min_le_min le_rfl ?_
  have h1 := rootL_map_le hd2 measurableSet_D0 hN (gmc (alpha d γ) g) hr hR (Real.rpow_pos_of_pos hm (theta d γ)) hsubD
  refine h1.trans (le_of_eq ?_)
  rw [Real.rpow_neg hm.le]

/-! ### The comparison at the zoom -/

section Compare

variable {γ : ℝ} (hγ : InRange d γ)
include hγ

/-- `𝔚` at the zoom, on the good event. -/
theorem coneW_zoom_le {r R ε b : ℝ} (A : ℝ≥0∞) {z : Euc d} {g : DistRd d} (hr : 0 < r) (hR : 0 < R) (hε : 0 ≤ ε)
    (hGγ : ∃ μ, IsGMCLimit γ (gZ (alpha d γ) z g) μ) (hGα : ∃ μ, IsGMCLimit (alpha d γ) (gZ (alpha d γ) z g) μ)
    (hBD : ∀ u, simT r z u ∈ closedBall (0 : Euc d) R → u ∈ D0 d)
    (hBf : ∀ u, simT r z u ∈ closedBall (0 : Euc d) R → |fZ d (alpha d γ) z u - fZ d (alpha d γ) z z| ≤ ε) :
    coneW d γ (alpha d γ) R A (coneMove (coupling d γ) z r (b + fZ d (alpha d γ) z z) (gZ (alpha d γ) z g)) ≤
      ENNReal.ofReal (Real.exp (alpha d γ * ε)) * (rootFz d γ (Real.exp (γ * b)) A (g + insF (alpha d γ) z) z +
        A * coneE d γ R (Real.exp (γ * ε) - Real.exp (-(γ * ε))) (coneMove (coupling d γ) z r (b + fZ d (alpha d γ) z z) (gZ (alpha d γ) z g))) +
        A * coneE d γ R (Real.exp (γ * ε) - Real.exp (-(γ * ε))) (coneMove (coupling d γ) z r (b + fZ d (alpha d γ) z z) (gZ (alpha d γ) z g)) := by
  have hd2 : 2 ≤ d := by have := hγ.three_le; omega
  have hγ0 := hγ.pos
  have hα0 := hγ.alpha_pos
  set α := alpha d γ with hα
  set G := gZ α z g with hG
  set T := coneMove (coupling d γ) z r (b + fZ d α z z) G with hT
  rw [add_insF_eq hd2 α z g, ← hG]
  have hm : 0 < Real.exp (γ * b) := Real.exp_pos _
  have hsubD : ∀ x, simT r z x ∈ closedBall (0 : Euc d) (R / 4) → x ∈ D0 d := fun x hx =>
    hBD x (closedBall_subset_closedBall (by linarith) hx)
  have hzm := rootW_map_le hγ A hr hR hm z (G + distOfFun (fZ d α z)) hsubD
  obtain ⟨h1, h2⟩ := zoomMeasures hγ (b := b) hr hGγ hBD hBf
  have h3 := zoomMass_le hγ (b := b) hr hGα hBf
  have hfinM := isFiniteMeasure_restrict_closedBall γ T R
  have hfinμ := isFiniteMeasure_restrict_closedBall α T R
  -- the mass at the zoom is finite
  have hfinμ' : IsFiniteMeasure ((ENNReal.ofReal (Real.exp (γ * b) ^ theta d γ * r ^ (2 - (d : ℝ))) • (gmc α (G + distOfFun (fZ d α z))).map (simT r z)).restrict (closedBall 0 R)) := by
    refine ⟨(h3 univ).trans_lt ?_⟩
    simp only [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hκ0 : 0 < Real.exp (-(γ * ε)) := Real.exp_pos _
  have hκ1 : Real.exp (-(γ * ε)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hc'1 : 1 ≤ Real.exp (γ * ε) := Real.one_le_exp (by positivity)
  have hc1 : 1 ≤ Real.exp (α * ε) := Real.one_le_exp (by positivity)
  have hmain := rootW_le_of_ratio R A hκ0 hκ1 hc'1 hc1 h1 h2 h3
  have hE : nzProb ((Real.exp (γ * ε) - Real.exp (-(γ * ε))) * ((gmc γ T).restrict (closedBall 0 R) univ).toReal) =
      coneE d γ R (Real.exp (γ * ε) - Real.exp (-(γ * ε))) T := by
    unfold coneE
    rw [Measure.restrict_apply_univ]
  rw [hE] at hmain
  unfold coneW
  refine hmain.trans ?_
  gcongr

end Compare

/-- The zoom radius below which the event of the comparison holds. -/
theorem exists_good_radius (hd : 2 ≤ d) {z : Euc d} (hz : z ∈ D0 d) (α : ℝ) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ K₀ : ℝ, ∀ r, 0 < r → r ≤ Real.exp (-K₀) → (∀ u, simT r z u ∈ closedBall (0 : Euc d) R → u ∈ D0 d) ∧
      ∀ u, simT r z u ∈ closedBall (0 : Euc d) R → |fZ d α z u - fZ d α z z| ≤ ε := by
  have hop : IsOpen (D0 d) := isOpen_ball
  obtain ⟨ρ₁, hρ₁, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hop.mem_nhds hz)
  have hc := (continuous_fZ hd α z).continuousAt (x := z)
  obtain ⟨ρ₂, hρ₂, hf⟩ := Metric.continuousAt_iff.1 hc ε hε
  set ρ := min ρ₁ (ρ₂ / 2) with hρ
  have hρ0 : 0 < ρ := lt_min hρ₁ (half_pos hρ₂)
  refine ⟨-Real.log (ρ / R), fun r hr hle => ?_⟩
  have hle' : r ≤ ρ / R := by
    rw [neg_neg, Real.exp_log (div_pos hρ0 hR)] at hle
    exact hle
  have hrR : r * R ≤ ρ := by rwa [le_div_iff₀ hR] at hle'
  have hclose : ∀ u, simT r z u ∈ closedBall (0 : Euc d) R → ‖u - z‖ ≤ ρ := by
    intro u hu
    have h1 : ‖simT r z u‖ ≤ R := by simpa using hu
    have h2 : ‖simT r z u‖ = r⁻¹ * ‖u - z‖ := by
      unfold simT
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    rw [h2, inv_mul_le_iff₀ hr] at h1
    exact h1.trans hrR
  refine ⟨fun u hu => hb ?_, fun u hu => ?_⟩
  · rw [mem_closedBall, dist_eq_norm]
    exact (hclose u hu).trans (min_le_left _ _)
  · have h1 : dist u z < ρ₂ := by
      rw [dist_eq_norm]
      have := (hclose u hu).trans (min_le_right _ _)
      linarith
    have := hf h1
    rw [Real.dist_eq] at this
    exact this.le

/-- `rootW` is at most `A`. -/
lemma rootW_le (R : ℝ) (A : ℝ≥0∞) {M μ : Config (Euc d)} (hM : IsPoissonLaw M (pppLaw M)) : rootW R A M μ ≤ A := by
  have := hM.prob
  unfold rootW
  calc ∫⁻ N, min A (rootL R N μ) ∂pppLaw M ≤ ∫⁻ _, A ∂pppLaw M := lintegral_mono fun N => min_le_left _ _
    _ = A := by simp

/-! ### Measurability of the integrand of (4.f) -/

lemma measurable_lamM_param (β : ℝ) {P : Type*} [MeasurableSpace P] {M : P → ℝ} {G : P → DistRd d} (hM : Measurable M) (hG : Measurable G) :
    Measurable fun p => lamM β (M p) (G p) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [lamM, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs]
  exact hM.ennreal_ofReal.mul ((Measure.measurable_coe (hs.inter measurableSet_D0)).comp ((measurable_gmc β).comp hG))

theorem measurable_rootFz (γ : ℝ) (A : ℝ≥0∞) {P : Type*} [MeasurableSpace P] {M : P → ℝ} {G : P → DistRd d} {Z : P → Euc d} (hM : Measurable M)
    (hG : Measurable G) (hZ : Measurable Z) : Measurable fun p => rootFz d γ (M p) A (G p) (Z p) := by
  have hI := measurable_lamM_param (d := d) γ hM hG
  have hσ : ∀ p, SigmaFinite (lamM γ (M p) (G p)) := fun p => inferInstance
  have hf : Measurable fun q : P × Config (Euc d) => min A (ENNReal.ofReal (M q.1 ^ (-theta d γ)) *
      rootSum (D0 d) q.2 (gmc (alpha d γ) (G q.1)) (Z q.1)) := by
    refine measurable_const.min (Measurable.mul ?_ ?_)
    · exact ((hM.comp measurable_fst).pow_const _).ennreal_ofReal
    · exact measurable_rootSum measurableSet_D0 measurable_snd ((measurable_gmc _).comp (hG.comp measurable_fst)) (hZ.comp measurable_fst)
  exact Measurable.lintegral_kernel_prod_right' (κ := pppKernel hI hσ) hf

/-- The integral of the integrand of (4.f) over the field, at level `e^{γb}`. -/
noncomputable def tZ (d : ℕ) (γ : ℝ) (A : ℝ≥0∞) (z : Euc d) (b : ℝ) : ℝ≥0∞ :=
  ∫⁻ g, rootFz d γ (Real.exp (γ * b)) A (g + insF (alpha d γ) z) z ∂normLGFLaw d

/-- `φ_n(z)`: the average of `tZ` over the levels `b ∈ (0, n]`. -/
noncomputable def phiZ (d : ℕ) (γ : ℝ) (A : ℝ≥0∞) (z : Euc d) (n : ℕ) : ℝ≥0∞ :=
  (ENNReal.ofReal n)⁻¹ * ∫⁻ b in Ioc (0 : ℝ) n, tZ d γ A z b

theorem measurable_tZ_param (hd : 2 ≤ d) (γ : ℝ) (A : ℝ≥0∞) : Measurable fun p : Euc d × ℝ => tZ d γ A p.1 p.2 := by
  have := (normLGFLaw_spec d hd).1
  have hG : Measurable fun q : (Euc d × ℝ) × DistRd d => q.2 + insF (alpha d γ) q.1.1 :=
    measurable_add_insF hd _ measurable_snd (measurable_fst.comp measurable_fst)
  have hM : Measurable fun q : (Euc d × ℝ) × DistRd d => Real.exp (γ * q.1.2) := by fun_prop
  have hZ : Measurable fun q : (Euc d × ℝ) × DistRd d => q.1.1 := measurable_fst.comp measurable_fst
  exact (measurable_rootFz γ A hM hG hZ).lintegral_prod_right'

/-! ### The pointwise inequality -/

section Pointwise

variable {γ : ℝ} (hγ : InRange d γ)
include hγ

/-- The comparison for one field and one level. -/
theorem coneW_zoomField_le {R ε K₀ : ℝ} (A : ℝ≥0∞) {z : Euc d} (hR : 0 < R) (hε : 0 ≤ ε)
    (hK₀ : ∀ r, 0 < r → r ≤ Real.exp (-K₀) → (∀ u, simT r z u ∈ closedBall (0 : Euc d) R → u ∈ D0 d) ∧
      ∀ u, simT r z u ∈ closedBall (0 : Euc d) R → |fZ d (alpha d γ) z u - fZ d (alpha d γ) z z| ≤ ε) {g : DistRd d}
    (hGγ : ∃ μ, IsGMCLimit γ (gZ (alpha d γ) z g) μ) (hGα : ∃ μ, IsGMCLimit (alpha d γ) (gZ (alpha d γ) z g) μ)
    (hreg : IsRegularAt (coupling d γ) z (gZ (alpha d γ) z g)) (b : ℝ) :
    coneW d γ (alpha d γ) R A (zoomField d γ z (b + fZ d (alpha d γ) z z) g) ≤
      ENNReal.ofReal (Real.exp (alpha d γ * ε)) * rootFz d γ (Real.exp (γ * b)) A (g + insF (alpha d γ) z) z +
        (ENNReal.ofReal (Real.exp (alpha d γ * ε)) + 1) * A * coneE d γ R (Real.exp (γ * ε) - Real.exp (-(γ * ε))) (zoomField d γ z (b + fZ d (alpha d γ) z z) g) +
        A * (lowEvent (coupling d γ) z (alpha d γ) K₀ (b + fZ d (alpha d γ) z z)).indicator 1 g := by
  set y := b + fZ d (alpha d γ) z z with hy
  set r := zoomR (coupling d γ) z (gZ (alpha d γ) z g) y with hr
  have hr0 : 0 < r := zoomR_pos _ _ _ _
  by_cases hle : r ≤ Real.exp (-K₀)
  · obtain ⟨hBD, hBf⟩ := hK₀ r hr0 hle
    have h1 := coneW_zoom_le hγ (b := b) A hr0 hR hε hGγ hGα hBD hBf
    refine le_trans ?_ le_self_add
    unfold zoomField
    rw [← hr]
    refine h1.trans (le_of_eq ?_)
    ring
  · have hmem := mem_lowEvent_of_zoomR_gt hreg (not_le.1 hle)
    rw [indicator_of_mem hmem]
    refine le_trans ?_ le_add_self
    simp only [Pi.one_apply, mul_one]
    have hfin := isFiniteMeasure_restrict_closedBall γ (zoomField d γ z y g) R
    exact rootW_le R A (isPoissonLaw_pppLaw _)

end Pointwise

/-! ### The level averages, from Input 4.H -/

/-- Comparison of integrals from comparison on sets (layer cake). -/
theorem lintegral_le_of_measure_le {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [SFinite μ] [SFinite ν] {ε : ℝ≥0∞} (h : ∀ E, MeasurableSet E → μ E ≤ ν E + ε)
    {F : X → ℝ≥0∞} (hF : Measurable F) {B : ℝ} (hB : 0 ≤ B) (hFB : ∀ x, F x ≤ ENNReal.ofReal B) :
    ∫⁻ x, F x ∂μ ≤ ∫⁻ x, F x ∂ν + ENNReal.ofReal B * ε := by
  set f : X → ℝ := fun x => (F x).toReal with hf
  have hfm : Measurable f := hF.ennreal_toReal
  have hne : ∀ x, F x ≠ ⊤ := fun x => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hFB x)
  have hF' : ∀ x, F x = ENNReal.ofReal (f x) := fun x => (ENNReal.ofReal_toReal (hne x)).symm
  have hf0 : ∀ x, 0 ≤ f x := fun x => ENNReal.toReal_nonneg
  have hfB : ∀ x, f x ≤ B := fun x => ENNReal.toReal_le_of_le_ofReal hB (hFB x)
  simp_rw [hF']
  rw [lintegral_eq_lintegral_meas_lt μ (ae_of_all _ hf0) hfm.aemeasurable, lintegral_eq_lintegral_meas_lt ν (ae_of_all _ hf0) hfm.aemeasurable]
  have hempty : ∀ t, t ∈ Ioi B → {a | t < f a} = ∅ := fun t ht => by
    ext a
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    exact (hfB a).trans (le_of_lt ht)
  have hsplit : ∫⁻ t in Ioi (0 : ℝ), μ {a | t < f a} ≤ ∫⁻ t in Ioc (0 : ℝ) B, μ {a | t < f a} := by
    rw [← Ioc_union_Ioi_eq_Ioi hB]
    refine (lintegral_union_le _ _ _).trans ?_
    have h0 : ∫⁻ t in Ioi B, μ {a | t < f a} = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0) (fun t ht => by simp only [hempty t ht, measure_empty])]
      simp
    rw [h0, add_zero]
  refine hsplit.trans ?_
  have hνm : Measurable fun t : ℝ => ν {a | t < f a} := by
    refine Antitone.measurable fun s t hst => measure_mono fun a ha => ?_
    exact lt_of_le_of_lt hst ha
  calc ∫⁻ t in Ioc (0 : ℝ) B, μ {a | t < f a}
      ≤ ∫⁻ t in Ioc (0 : ℝ) B, (ν {a | t < f a} + ε) := lintegral_mono fun t => h _ (measurableSet_lt measurable_const hfm)
    _ = (∫⁻ t in Ioc (0 : ℝ) B, ν {a | t < f a}) + ENNReal.ofReal B * ε := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
    _ ≤ _ := add_le_add (lintegral_mono_set (Ioc_subset_Ioi_self : Ioc (0 : ℝ) B ⊆ Ioi 0)) le_rfl

section Level

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

/-- The level average of a bounded measurable functional, as an integral against a finite measure. -/
theorem levelAverage_eq (hd : 2 ≤ d) {Z : ℝ × DistRd d → DistRd d} (hZ : Measurable Z) {z : Euc d}
    (hZe : ∀ᵐ g ∂normLGFLaw d, ∀ y, zoomField d γ z y g = Z (y, g)) (a L : ℝ) {F : DistRd d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y in Ioc a (a + L), ∫⁻ g, F (zoomField d γ z y g) ∂normLGFLaw d = ∫⁻ f, F f ∂(((volume.restrict (Ioc a (a + L))).prod (normLGFLaw d)).map Z) := by
  have := (normLGFLaw_spec d hd).1
  rw [lintegral_map hF hZ, lintegral_prod (fun p : ℝ × DistRd d => F (Z p)) (hF.comp hZ).aemeasurable]
  refine lintegral_congr fun y => lintegral_congr_ae ?_
  filter_upwards [hZe] with g hg
  rw [hg y]

/-- **The limit along level averages**, for a bounded measurable functional. -/
theorem tendsto_levelAverage (hd : 2 ≤ d) (hI : Input4H d γ) (H : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) {z : Euc d} (hz : z ∈ D0 d) (a : ℝ)
    {F : DistRd d → ℝ≥0∞} (hF : Measurable F) {B : ℝ} (hB : 0 < B) (hFB : ∀ f, F f ≤ ENNReal.ofReal B) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal n)⁻¹ * ∫⁻ y in Ioc a (a + n), ∫⁻ g, F (zoomField d γ z y g) ∂normLGFLaw d) atTop (𝓝 (∫⁻ f, F f ∂P.map h)) := by
  have hprob := (normLGFLaw_spec d hd).1
  have hPm : IsProbabilityMeasure (P.map h) := (Measure.isProbabilityMeasure_map_iff H.measurable.aemeasurable).2 inferInstance
  obtain ⟨Z, hZ, hZe⟩ := hI.joint z hz
  have hfin : ∫⁻ f, F f ∂P.map h ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := B)) ?_
    calc _ ≤ ∫⁻ _, ENNReal.ofReal B ∂P.map h := lintegral_mono hFB
      _ = ENNReal.ofReal B := by simp
  -- the mixture
  let Mix : ℕ → Measure (DistRd d) := fun n => (ENNReal.ofReal n)⁻¹ • (((volume.restrict (Ioc a (a + n))).prod (normLGFLaw d)).map Z)
  have hMixInt : ∀ n : ℕ, (ENNReal.ofReal n)⁻¹ * ∫⁻ y in Ioc a (a + n), ∫⁻ g, F (zoomField d γ z y g) ∂normLGFLaw d = ∫⁻ f, F f ∂Mix n := by
    intro n
    simp only [Mix]
    rw [levelAverage_eq hd hZ hZe a n hF, lintegral_smul_measure]
    rfl
  have hMixSet : ∀ (n : ℕ) (E : Set (DistRd d)), MeasurableSet E → Mix n E = (ENNReal.ofReal n)⁻¹ * ∫⁻ y in Ioc a (a + n), normLGFLaw d {g | zoomField d γ z y g ∈ E} := by
    intro n E hE
    simp only [Mix, Measure.smul_apply, smul_eq_mul]
    rw [Measure.map_apply hZ hE, Measure.prod_apply (hZ hE)]
    congr 1
    refine lintegral_congr fun y => measure_congr ?_
    filter_upwards [hZe] with g hg
    apply propext
    show Z (y, g) ∈ E ↔ zoomField d γ z y g ∈ E
    rw [hg y]
  have hMixFin : ∀ n : ℕ, 1 ≤ n → IsFiniteMeasure (Mix n) := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    refine ⟨?_⟩
    simp only [Mix, Measure.smul_apply, smul_eq_mul]
    rw [Measure.map_apply hZ MeasurableSet.univ, preimage_univ, ← univ_prod_univ, Measure.prod_prod]
    refine ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 hn0)) ?_
    simp
  simp_rw [hMixInt]
  rw [ENNReal.tendsto_nhds hfin]
  intro ε hε
  -- a real gap
  set ε' := min ε 1 with hε'
  have hε'0 : 0 < ε' := lt_min hε one_pos
  have hε't : ε' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hε'r : 0 < ε'.toReal := ENNReal.toReal_pos hε'0.ne' hε't
  set η := ε'.toReal / B with hη
  have hη0 : 0 < η := div_pos hε'r hB
  have hBη : ENNReal.ofReal B * ENNReal.ofReal η ≤ ε := by
    rw [← ENNReal.ofReal_mul hB.le, hη, mul_div_cancel₀ _ hB.ne', ENNReal.ofReal_toReal hε't]
    exact min_le_left _ _
  obtain ⟨N₀, hN₀, hlim⟩ := hI.local_limit Ω _ P inferInstance h H z hz a η hη0
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (max N₀ 1)
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have hnR : max N₀ 1 ≤ (n : ℝ) := hn₀.trans (by exact_mod_cast hn)
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ n := (le_max_right _ _).trans hnR
    exact_mod_cast this
  have := hMixFin n hn1
  have hset : ∀ E, MeasurableSet E → |(Mix n E).toReal - (P.map h).real E| ≤ η := by
    intro E hE
    rw [hMixSet n E hE]
    exact hlim n ((le_max_left _ _).trans hnR) E hE
  have h1 : ∀ E, MeasurableSet E → Mix n E ≤ (P.map h) E + ENNReal.ofReal η := by
    intro E hE
    have h2 := (abs_le.1 (hset E hE)).2
    have h3 : (Mix n E).toReal ≤ (P.map h).real E + η := by linarith
    calc Mix n E = ENNReal.ofReal (Mix n E).toReal := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal ((P.map h).real E + η) := ENNReal.ofReal_le_ofReal h3
      _ = _ := by
          rw [ENNReal.ofReal_add measureReal_nonneg hη0.le]
          congr 1
          exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  have h2 : ∀ E, MeasurableSet E → (P.map h) E ≤ Mix n E + ENNReal.ofReal η := by
    intro E hE
    have h2 := (abs_le.1 (hset E hE)).1
    have h3 : (P.map h).real E ≤ (Mix n E).toReal + η := by linarith
    calc (P.map h) E = ENNReal.ofReal ((P.map h).real E) := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal ((Mix n E).toReal + η) := ENNReal.ofReal_le_ofReal h3
      _ = _ := by
          rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hη0.le, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have h3 := lintegral_le_of_measure_le h1 hF hB.le hFB
  have h4 := lintegral_le_of_measure_le h2 hF hB.le hFB
  refine ⟨?_, h3.trans (by gcongr)⟩
  rw [tsub_le_iff_right]
  exact h4.trans (by gcongr)

end Level

end GMCTilings.Normalizer
