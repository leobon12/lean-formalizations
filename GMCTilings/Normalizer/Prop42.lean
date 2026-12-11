import GMCTilings.Normalizer.Field

/-!
# Proposition 4.2: `E ∑_v π_m(v) ≤ C m^ϑ`

(4.3) is `lintegral_sumClip` with the input (4.c). The shift rule of Lemma 4.D is replaced by (D2) on an inner ball (`gmc_insF_ball_ge`): only almost sure existence of the shifted chaos is needed, and (4.c) gives it for almost
every `(v, w)` (`ae_ae_ae_exists_limit`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace GMCTilings.Normalizer

open HigherDimLQGMetric BouRabeeGwynne GMCTilings.Voronoi GMCTilings.Poisson
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The intensity `m M` of `𝒫_m`, with `M = μ_{g,β}|_{D₀}`. -/
noncomputable def lamM (β m : ℝ) (g : DistRd d) : Config (Euc d) := ENNReal.ofReal m • (gmc β g).restrict (D0 d)

lemma gmc_ball_ne_top (β : ℝ) (g : DistRd d) (x : Euc d) (r : ℝ) : gmc β g (ball x r) ≠ ⊤ := by
  have := isLocallyFiniteMeasure_gmc β g
  exact ((measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall x r).measure_lt_top).ne

instance instIsFiniteMeasureLamM (β m : ℝ) (g : DistRd d) : IsFiniteMeasure (lamM β m g) := by
  refine ⟨?_⟩
  simp only [lamM, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (gmc_ball_ne_top β g 0 _).lt_top

lemma measurable_smul_config (c : ℝ≥0∞) : Measurable fun N : Config (Euc d) => (c • N : Config (Euc d)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [Measure.smul_apply, smul_eq_mul]
  exact (Measure.measurable_coe hs).const_mul c

lemma measurable_lamM (β m : ℝ) : Measurable (lamM β m : DistRd d → Config (Euc d)) :=
  (measurable_smul_config _).comp ((measurable_config_restrict measurableSet_D0).comp (measurable_gmc β))

lemma locPart_lamM (β m : ℝ) (g : DistRd d) : locPart (lamM β m g) = lamM β m g :=
  locPart_of_isLocallyFinite _

/-! ### Measurability of the void integrals -/

/-- The mass of the ball at the foot point. -/
lemma measurable_mass_foot {P : Type*} [MeasurableSpace P] {K : P → Config (Euc d)} (hK : Measurable K) (hK' : ∀ p, locPart (K p) = K p)
    {Y V : P → Euc d} (hY : Measurable Y) (hV : Measurable V) : Measurable fun p => K p (ball (Y p) ‖Y p - V p‖) := by
  have hA : MeasurableSet {q : P × Euc d | dist q.2 (Y q.1) < ‖Y q.1 - V q.1‖} :=
    measurableSet_lt (measurable_snd.dist (hY.comp measurable_fst)) ((hY.comp measurable_fst).sub (hV.comp measurable_fst)).norm
  have h := measurable_locPart_section hK hA
  convert h using 2 with p
  rw [hK']
  rfl

theorem measurable_voidKer {D : Set (Euc d)} (hD : MeasurableSet D) {P : Type*} [MeasurableSpace P] {K : P → Config (Euc d)} (hK : Measurable K)
    (hK' : ∀ p, locPart (K p) = K p) {V W X : P → Euc d} (hV : Measurable V) (hW : Measurable W) (hX : Measurable X) :
    Measurable fun p => voidKer D (K p) (V p) (W p) (X p) := by
  have hm := measurable_mass_foot hK hK' (measurable_footPoint hV hW hX) hV
  have hf : Measurable fun p => ENNReal.ofReal (Real.exp (-(K p (ball (footPoint (V p) (W p) (X p)) ‖footPoint (V p) (W p) (X p) - V p‖)).toReal)) :=
    ENNReal.measurable_ofReal.comp hm.ennreal_toReal.neg.exp
  have hs := measurableSet_cylBase hD hV hW hX
  have e : (fun p => voidKer D (K p) (V p) (W p) (X p)) = {p | X p ∈ cylBase D (V p) (W p)}.indicator
      fun p => ENNReal.ofReal (Real.exp (-(K p (ball (footPoint (V p) (W p) (X p)) ‖footPoint (V p) (W p) (X p) - V p‖)).toReal)) := by
    funext p
    unfold voidKer
    by_cases h : X p ∈ cylBase D (V p) (W p)
    · rw [indicator_of_mem h, indicator_of_mem (show p ∈ {p | X p ∈ cylBase D (V p) (W p)} from h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (show p ∉ {p | X p ∈ cylBase D (V p) (W p)} from h)]
  rw [e]
  exact hf.indicator hs

theorem measurable_voidF {D : Set (Euc d)} (hD : MeasurableSet D) {P : Type*} [MeasurableSpace P] {K : P → Config (Euc d)} (hK : Measurable K)
    (hK' : ∀ p, locPart (K p) = K p) {V W : P → Euc d} (hV : Measurable V) (hW : Measurable W) :
    Measurable fun p => voidF D (K p) (V p) (W p) := by
  classical
  unfold voidF
  refine Measurable.ite (measurableSet_eq_fun hW hV) measurable_const (Measurable.div ?_ ?_)
  · have : Measurable fun q : P × Euc d => voidKer D (K q.1) (V q.1) (W q.1) q.2 :=
      measurable_voidKer hD (hK.comp measurable_fst) (fun q => hK' q.1) (hV.comp measurable_fst) (hW.comp measurable_fst) measurable_snd
    exact this.lintegral_prod_right'
  · exact ENNReal.measurable_ofReal.comp ((hW.sub hV).norm.pow_const 2)

/-! ### (4.3), given the field, for `m M` -/

lemma lintegral_lamM (β m : ℝ) (g : DistRd d) (F : Euc d → ℝ≥0∞) :
    ∫⁻ w, F w ∂lamM β m g = ENNReal.ofReal m * ∫⁻ w in D0 d, F w ∂gmc β g := by
  unfold lamM
  rw [lintegral_smul_measure]
  rfl

theorem lintegral_sumClip_lamM (β m : ℝ) (g : DistRd d) :
    ∫⁻ N, sumClip (D0 d) N ∂pppLaw (lamM β m g) =
      ENNReal.ofReal m * ENNReal.ofReal m * ∫⁻ v in D0 d, ∫⁻ w in D0 d, voidF (D0 d) (lamM β m g) v w ∂gmc β g ∂gmc β g := by
  rw [lintegral_sumClip measurableSet_D0 (isPoissonLaw_pppLaw (lamM β m g))]
  simp_rw [lintegral_lamM β m g]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]

/-! ### The Laplace bound at the shifted field -/

section Shift

variable {β m : ℝ} {D q C c₃ K₀ : ℝ}

/-- The bound `ψ_m(R)`. -/
noncomputable def psiM (β D q C c₃ K₀ m R : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal C * lapJ β D q (c₃ * m) (Real.log (1 / R) + K₀)

lemma measurable_lapJ (β D q c : ℝ) : Measurable (lapJ β D q c) := by
  have hG : Measurable fun y : ℝ => ENNReal.ofReal (min 1 ((c * Real.exp y) ^ (-q))) := by fun_prop
  have h1 := Measure.measurable_lintegral hG
  have h2 : Measurable fun v : ℝ => (((-D * v, (β ^ 2 * v).toNNReal)) : ℝ × ℝ≥0) := by fun_prop
  exact h1.comp (measurable_gaussianReal.comp h2)

lemma measurable_psiM : Measurable (psiM β D q C c₃ K₀ m) := by
  unfold psiM
  exact ((measurable_lapJ _ _ _ _).comp (by fun_prop)).const_mul _

/-- The exponential at the shifted field, on the cylinder. -/
theorem lintegral_exp_shift_le (hd : 2 ≤ d) (hm : 0 < m) {v w y : Euc d} (hv : ‖v‖ < 1 / 4) (hw : ‖w‖ < 1 / 4) (hvw : v ≠ w) (hy : ‖y‖ < 1 / 4)
    (hyb : ‖y - w‖ = ‖y - v‖)
    (hlim : ∀ᵐ g ∂normLGFLaw d, IsGMCLimit β g (gmc β g))
    (hlim' : ∀ᵐ g ∂normLGFLaw d, IsGMCLimit β (g + insF β v + insF β w) (gmc β (g + insF β v + insF β w)))
    (hL : ∀ x : Rd d, ‖x‖ ≤ 1 → ∀ r, 0 < r → r ≤ 1 / 2 → ∀ K, 0 < K →
      ∫⁻ g, ENNReal.ofReal (Real.exp (-(K * r ^ (-2 * β ^ 2) * (gmc β g (ball x (1 / 16 * r))).toReal))) ∂normLGFLaw d ≤
        ENNReal.ofReal C * lapJ β D q (c₃ * K) (Real.log (1 / r) + K₀)) :
    ∫⁻ g, ENNReal.ofReal (Real.exp (-(lamM β m (g + insF β v + insF β w) (ball y ‖y - v‖)).toReal)) ∂normLGFLaw d ≤
      psiM β D q C (c₃ * cE d β) K₀ m ‖y - v‖ := by
  set R := ‖y - v‖ with hR
  have hR0 : 0 < R := by
    refine norm_pos_iff.2 (sub_ne_zero.2 fun h => hvw ?_)
    have h1 : ‖y - w‖ = 0 := by rw [hyb, hR, h, sub_self, norm_zero]
    exact h.symm.trans (sub_eq_zero.1 (norm_eq_zero.1 h1))
  have hR2 : R ≤ 1 / 2 := by
    have := norm_sub_le y v
    linarith
  obtain ⟨y₀, hy₀, hsub⟩ := exists_inner_ball hy hR0 hR2
  have hK : 0 < m * cE d β := mul_pos hm (cE_pos d β)
  have h1 := hL y₀ hy₀ R hR0 hR2 _ hK
  have e16 : 1 / 16 * R = R / 16 := by ring
  rw [e16] at h1
  have e2 : c₃ * (m * cE d β) = c₃ * cE d β * m := by ring
  rw [e2] at h1
  refine le_trans (lintegral_mono_ae ?_) h1
  filter_upwards [hlim, hlim'] with g hg hg'
  have h2 := gmc_insF_ball_ge hd hR0 (by linarith : ‖v‖ ≤ 1) (by linarith : ‖w‖ ≤ 1) (rfl : ‖y - v‖ = R) hyb hsub hg hg'
  set g' := g + insF β v + insF β w with hg''
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_))
  have hmass : lamM β m g' (ball y R) = ENNReal.ofReal m * gmc β g' (ball y R ∩ D0 d) := by
    simp only [lamM, Measure.smul_apply, smul_eq_mul]
    rw [Measure.restrict_apply measurableSet_ball]
  have hne : gmc β g' (ball y R ∩ D0 d) ≠ ⊤ := ne_top_of_le_ne_top (gmc_ball_ne_top β g' y R) (measure_mono inter_subset_left)
  rw [hmass, ENNReal.toReal_mul, ENNReal.toReal_ofReal hm.le]
  have h3 := ENNReal.toReal_mono hne h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (cE_pos d β).le (by positivity))] at h3
  calc m * cE d β * R ^ (-2 * β ^ 2) * (gmc β g (ball y₀ (R / 16))).toReal
      = m * (cE d β * R ^ (-2 * β ^ 2) * (gmc β g (ball y₀ (R / 16))).toReal) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 hm.le

/-- The conductance integrand at the shifted field. -/
theorem lintegral_voidF_shift_le (hd : 2 ≤ d) (hm : 0 < m) {v w : Euc d} (hv : ‖v‖ < 1 / 4) (hw : ‖w‖ < 1 / 4) (hvw : v ≠ w)
    (hlim : ∀ᵐ g ∂normLGFLaw d, IsGMCLimit β g (gmc β g))
    (hlim' : ∀ᵐ g ∂normLGFLaw d, IsGMCLimit β (g + insF β v + insF β w) (gmc β (g + insF β v + insF β w)))
    (hL : ∀ x : Rd d, ‖x‖ ≤ 1 → ∀ r, 0 < r → r ≤ 1 / 2 → ∀ K, 0 < K →
      ∫⁻ g, ENNReal.ofReal (Real.exp (-(K * r ^ (-2 * β ^ 2) * (gmc β g (ball x (1 / 16 * r))).toReal))) ∂normLGFLaw d ≤
        ENNReal.ofReal C * lapJ β D q (c₃ * K) (Real.log (1 / r) + K₀)) :
    ∫⁻ g, voidF (D0 d) (lamM β m (g + insF β v + insF β w)) v w ∂normLGFLaw d ≤
      (∫⁻ x, (cylBase (D0 d) v w).indicator (fun x => psiM β D q C (c₃ * cE d β) K₀ m ‖footPoint v w x - v‖) x) / ENNReal.ofReal (‖w - v‖ ^ 2) := by
  have hne : w ≠ v := hvw.symm
  have hc : ENNReal.ofReal (‖w - v‖ ^ 2) ≠ 0 := by
    have : 0 < ‖w - v‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have := (normLGFLaw_spec d hd).1
  have hG : Measurable fun g : DistRd d => g + insF β v + insF β w :=
    measurable_add_insF hd β (measurable_add_insF hd β measurable_id measurable_const) measurable_const
  have hK : Measurable fun q : DistRd d × Euc d => lamM β m (q.1 + insF β v + insF β w) := (measurable_lamM β m).comp (hG.comp measurable_fst)
  have hker : Measurable fun q : DistRd d × Euc d => voidKer (D0 d) (lamM β m (q.1 + insF β v + insF β w)) v w q.2 :=
    measurable_voidKer measurableSet_D0 hK (fun _ => locPart_lamM _ _ _) measurable_const measurable_const measurable_snd
  simp only [voidF, hne, ↓reduceIte, voidInt]
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hc)]
  refine mul_le_mul_left ?_ _
  rw [lintegral_lintegral_swap hker.aemeasurable]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ cylBase (D0 d) v w
  · rw [indicator_of_mem hx]
    simp only [voidKer, indicator_of_mem hx]
    have hy : ‖footPoint v w x‖ < 1 / 4 := by simpa using hx.1
    exact lintegral_exp_shift_le hd hm hv hw hvw hy (norm_footPoint_sub hvw x) hlim hlim' hL
  · simp [voidKer, indicator_of_notMem hx]

end Shift

/-! ### Almost sure existence at the shifted field -/

lemma ae_ae_of_lintegral_eq_zero {f : Euc d × Euc d → ℝ≥0∞} (hf : Measurable f)
    (h : ∫⁻ v in D0 d, ∫⁻ w in D0 d, f (v, w) = 0) :
    ∀ᵐ v ∂(volume.restrict (D0 d)), ∀ᵐ w ∂(volume.restrict (D0 d)), f (v, w) = 0 := by
  have hz := (lintegral_eq_zero_iff hf.lintegral_prod_right').1 h
  filter_upwards [hz] with v hv
  exact (lintegral_eq_zero_iff (hf.comp (measurable_const.prodMk measurable_id))).1 hv

/-- By (4.c), the shifted field has a limit, for almost every `(v, w)`. -/
theorem ae_ae_ae_exists_limit (hd : 2 ≤ d) {β : ℝ} (hins : InsertionInput d β) (hlim : ∀ᵐ g ∂normLGFLaw d, ∃ μ, IsGMCLimit β g μ) :
    ∀ᵐ v ∂(volume.restrict (D0 d)), ∀ᵐ w ∂(volume.restrict (D0 d)), ∀ᵐ g ∂normLGFLaw d, ∃ μ, IsGMCLimit β (g + insF β v + insF β w) μ := by
  have := (normLGFLaw_spec d hd).1
  obtain ⟨B, hB⟩ : ∃ B : Set (DistRd d), B = {g | ∃ μ, IsGMCLimit β g μ}ᶜ := ⟨_, rfl⟩
  have hBm : MeasurableSet B := hB ▸ (measurableSet_gmcExists β).compl
  have hBn : ∀ g, g ∉ B ↔ ∃ μ, IsGMCLimit β g μ := fun g => by simp [hB]
  obtain ⟨I, hI⟩ : ∃ I : DistRd d → ℝ≥0∞, I = B.indicator fun _ => (1 : ℝ≥0∞) := ⟨_, rfl⟩
  have hIm : Measurable I := hI ▸ measurable_const.indicator hBm
  have hF : Measurable fun p : DistRd d × Euc d × Euc d => I p.1 := hIm.comp measurable_fst
  have h := hins.two (fun g _ _ => I g) hF
  have h0 : ∫⁻ g, ∫⁻ _ in D0 d, ∫⁻ _ in D0 d, I g ∂gmc β g ∂gmc β g ∂normLGFLaw d = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hlim] with g hg
    have h1 : I g = 0 := by rw [hI]; exact indicator_of_notMem ((hBn g).2 hg) _
    simp [h1]
  rw [h0] at h
  have hQ : Measurable fun p : Euc d × Euc d => ENNReal.ofReal (qDens β p.1 * qDens β p.2 * Real.exp (β ^ 2 * covKer d p.1 p.2)) := by
    have hq : Measurable (qDens (d := d) β) := by
      unfold qDens
      have := (continuous_sphPot (d := d) hd).measurable
      fun_prop
    have hc := measurable_covKer (d := d) hd
    refine ENNReal.measurable_ofReal.comp (((hq.comp measurable_fst).mul (hq.comp measurable_snd)).mul ?_)
    exact (hc.const_mul _).exp
  have hb : Measurable fun p : Euc d × Euc d => ∫⁻ g, I (g + insF β p.1 + insF β p.2) ∂normLGFLaw d := by
    have hg : Measurable fun q : (Euc d × Euc d) × DistRd d => q.2 + insF β q.1.1 + insF β q.1.2 :=
      measurable_add_insF hd β (measurable_add_insF hd β measurable_snd (measurable_fst.comp measurable_fst)) (measurable_snd.comp measurable_fst)
    exact (hIm.comp hg).lintegral_prod_right'
  have hz := ae_ae_of_lintegral_eq_zero (hQ.mul hb) h.symm
  filter_upwards [hz] with v hv
  filter_upwards [hv] with w hw'
  have hpos : ENNReal.ofReal (qDens β v * qDens β w * Real.exp (β ^ 2 * covKer d v w)) ≠ 0 := by
    have : 0 < qDens β v * qDens β w * Real.exp (β ^ 2 * covKer d v w) :=
      mul_pos (mul_pos (qDens_pos _ _) (qDens_pos _ _)) (Real.exp_pos _)
    exact (ENNReal.ofReal_pos.2 this).ne'
  have h1 : ∫⁻ g, I (g + insF β v + insF β w) ∂normLGFLaw d = 0 := (mul_eq_zero.1 hw').resolve_left hpos
  have hGm : Measurable fun g : DistRd d => I (g + insF β v + insF β w) :=
    hIm.comp (measurable_add_insF hd β (measurable_add_insF hd β measurable_id measurable_const) measurable_const)
  filter_upwards [(lintegral_eq_zero_iff hGm).1 h1] with g hg
  by_contra hcon
  have hmem : g + insF β v + insF β w ∈ B := by
    by_contra hb'
    exact hcon ((hBn _).1 hb')
  have h2 : I (g + insF β v + insF β w) = 1 := by rw [hI]; exact indicator_of_mem hmem _
  have h3 : I (g + insF β v + insF β w) = 0 := hg
  rw [h2] at h3
  exact one_ne_zero h3

/-! ### The integral over the ball of radius `1/2` -/

/-- Polar coordinates for the radial integrand. -/
theorem lintegral_rpow_indicator_eq (hd : 1 ≤ d) (a : ℝ) {Ψ : ℝ → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ u : Euc d, ENNReal.ofReal (‖u‖ ^ a) * (ball (0 : Euc d) (1 / 2)).indicator (fun u => Ψ ‖u‖) u =
      (volume : Measure (Euc d)).toSphere univ * ∫⁻ ρ in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (ρ ^ (a + d - 1)) * Ψ ρ := by
  have hF : Measurable fun u : Euc d => ENNReal.ofReal (‖u‖ ^ a) * (ball (0 : Euc d) (1 / 2)).indicator (fun u => Ψ ‖u‖) u :=
    (ENNReal.measurable_ofReal.comp (measurable_norm.pow_const a)).mul ((hΨ.comp measurable_norm).indicator measurableSet_ball)
  rw [lintegral_polar hd hF]
  have hone : ∀ n : sphere (0 : Euc d) 1, ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (Module.finrank ℝ (Euc d) - 1)) *
      (ENNReal.ofReal (‖ρ • (n : Euc d)‖ ^ a) * (ball (0 : Euc d) (1 / 2)).indicator (fun u => Ψ ‖u‖) (ρ • (n : Euc d))) =
      ∫⁻ ρ in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (ρ ^ (a + d - 1)) * Ψ ρ := by
    intro n
    have hn : ‖(n : Euc d)‖ = 1 := by simp
    have e := setLIntegral_indicator (μ := (volume : Measure ℝ)) (s := Iio (1 / 2 : ℝ)) (t := Ioi (0 : ℝ))
      (f := fun ρ => ENNReal.ofReal (ρ ^ (a + d - 1)) * Ψ ρ) measurableSet_Iio
    rw [inter_comm, Ioi_inter_Iio] at e
    rw [← e]
    refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
    have hρ0 : (0 : ℝ) < ρ := hρ
    have hnorm : ‖ρ • (n : Euc d)‖ = ρ := by rw [norm_smul, hn, mul_one, Real.norm_of_nonneg hρ0.le]
    have hpow : ρ ^ (Module.finrank ℝ (Euc d) - 1) * ρ ^ a = ρ ^ (a + d - 1) := by
      rw [finrank_euclideanSpace_fin, ← Real.rpow_natCast, Nat.cast_sub hd, Nat.cast_one, ← Real.rpow_add hρ0]
      congr 1
      ring
    by_cases hlt : ρ < 1 / 2
    · have hmem : ρ • (n : Euc d) ∈ ball (0 : Euc d) (1 / 2) := by
        rw [mem_ball_zero_iff, hnorm]
        exact hlt
      rw [indicator_of_mem hmem, indicator_of_mem (show ρ ∈ Iio (1 / 2 : ℝ) from hlt), hnorm, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity), hpow]
    · have hmem : ρ • (n : Euc d) ∉ ball (0 : Euc d) (1 / 2) := by
        rw [mem_ball_zero_iff, hnorm]
        exact hlt
      rw [indicator_of_notMem hmem, indicator_of_notMem (show ρ ∉ Iio (1 / 2 : ℝ) from hlt)]
      simp
  simp_rw [hone]
  rw [lintegral_const, mul_comm]

/-- The translation: `y, v ∈ D₀` are at distance less than `1/2`. -/
theorem lintegral_D0_le {v : Euc d} (hv : ‖v‖ < 1 / 4) (a : ℝ) (Ψ : ℝ → ℝ≥0∞) :
    ∫⁻ y : Euc d, ENNReal.ofReal (‖y - v‖ ^ a) * (D0 d).indicator (fun y => Ψ ‖y - v‖) y ≤
      ∫⁻ u : Euc d, ENNReal.ofReal (‖u‖ ^ a) * (ball (0 : Euc d) (1 / 2)).indicator (fun u => Ψ ‖u‖) u := by
  rw [← lintegral_sub_right_eq_self (μ := (volume : Measure (Euc d))) (fun u => ENNReal.ofReal (‖u‖ ^ a) * (ball (0 : Euc d) (1 / 2)).indicator (fun u => Ψ ‖u‖) u) v]
  refine lintegral_mono fun y => ?_
  by_cases hy : y ∈ D0 d
  · have hmem : y - v ∈ ball (0 : Euc d) (1 / 2) := by
      rw [mem_ball_zero_iff]
      have hy' : ‖y‖ < 1 / 4 := by simpa using hy
      have := norm_sub_le y v
      linarith
    rw [indicator_of_mem hy, indicator_of_mem hmem]
  · rw [indicator_of_notMem hy]
    simp

/-! ### The exponents -/

section Exponents

variable {γ : ℝ}

/-- `D_γ = d - 3γ²/2`. -/
noncomputable def dGam (d : ℕ) (γ : ℝ) : ℝ := (d : ℝ) - 3 * γ ^ 2 / 2

/-- `λ = 2d - 2 - γ²`. -/
noncomputable def lGam (d : ℕ) (γ : ℝ) : ℝ := 2 * (d : ℝ) - 2 - γ ^ 2

lemma lGam_pos (hγ : InRange d γ) : 0 < lGam d γ := by
  have := hγ.three_le_real
  have := hγ.gamma_sq_lt_sixteenth
  unfold lGam
  linarith

/-- `s = 2 - ϑ`: the quadratic of Lemma 4.1 at `λ = 2d - 2 - γ²`. -/
theorem resS_eq (hγ : InRange d γ) : resS (dGam d γ) (γ ^ 2) (lGam d γ) = 2 - theta d γ := by
  have hd := hγ.three_le_real
  have hg := hγ.gamma_sq_lt_sixteenth
  have hth0 := hγ.theta_pos
  have hth1 := hγ.theta_lt_one
  have hσ : 0 < γ ^ 2 := by have := hγ.pos; positivity
  set D := dGam d γ with hD
  have hD0 : 0 < D := by rw [hD, dGam]; linarith
  set s := 2 - theta d γ with hs
  have hs0 : 0 < s := by rw [hs]; linarith
  have hid := hγ.theta_identity
  have hquad : D * s + γ ^ 2 / 2 * s ^ 2 = lGam d γ := by
    rw [hD, dGam, hs, lGam]
    nlinarith
  have hk : resK D (γ ^ 2) (lGam d γ) = D + γ ^ 2 * s := by
    unfold resK
    have : D ^ 2 + 2 * lGam d γ * γ ^ 2 = (D + γ ^ 2 * s) ^ 2 := by
      rw [← hquad]
      ring
    rw [this, Real.sqrt_sq (by positivity)]
  unfold resS
  rw [hk, add_sub_cancel_left, mul_div_cancel_left₀ _ hσ.ne']

end Exponents

/-! ### Proposition 4.2 -/

/-- The cylinder over the clipped bisector, as in the facet Jacobian. -/
lemma indicator_cylBase_eq (v w x : Euc d) (Ψ : ℝ → ℝ≥0∞) :
    (cylBase (D0 d) v w).indicator (fun x => Ψ ‖footPoint v w x - v‖) x =
      {x | cylT v w x ∈ Icc (0 : ℝ) 1}.indicator (fun x => (D0 d).indicator (fun y => Ψ ‖y - v‖) (footPoint v w x)) x := by
  by_cases h1 : cylT v w x ∈ Icc (0 : ℝ) 1
  · rw [indicator_of_mem (show x ∈ {x | cylT v w x ∈ Icc (0 : ℝ) 1} from h1)]
    by_cases h2 : footPoint v w x ∈ D0 d
    · rw [indicator_of_mem (show x ∈ cylBase (D0 d) v w from ⟨h2, h1⟩), indicator_of_mem h2]
    · rw [indicator_of_notMem (fun h => h2 h.1), indicator_of_notMem h2]
  · rw [indicator_of_notMem (show x ∉ {x | cylT v w x ∈ Icc (0 : ℝ) 1} from h1), indicator_of_notMem (fun h => h1 h.2)]

/-- The integral in `w`, given the bound of the conductance integrand. -/
theorem lintegral_inner_le (hd : 2 ≤ d) {κ A : ℝ} (hκ : κ ≤ d - 2) {Ψ : ℝ → ℝ≥0∞} (hΨ : Measurable Ψ) {v : Euc d} (hv : ‖v‖ < 1 / 4)
    {Q G : Euc d → ℝ≥0∞}
    (hb : ∀ᵐ w ∂(volume.restrict (D0 d)), Q w * G w ≤ ENNReal.ofReal A * (ENNReal.ofReal (‖w - v‖ ^ (-2 - κ)) *
      ∫⁻ x, (cylBase (D0 d) v w).indicator (fun x => Ψ ‖footPoint v w x - v‖) x)) :
    ∫⁻ w in D0 d, Q w * G w ≤ ENNReal.ofReal A * (ENNReal.ofReal (2 ^ ((d : ℝ) - 1 - κ)) * (volume : Measure (Euc d)).toSphere univ *
      ((volume : Measure (Euc d)).toSphere univ * ∫⁻ ρ in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (ρ ^ ((d : ℝ) - 2 - κ + d - 1)) * Ψ ρ)) := by
  have hd1 : 1 ≤ d := by omega
  refine (lintegral_mono_ae hb).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_right ?_ _
  simp_rw [indicator_cylBase_eq v _ _ Ψ]
  refine (setLIntegral_le_lintegral _ _).trans ?_
  have hg : Measurable ((D0 d).indicator fun y => Ψ ‖y - v‖) := (hΨ.comp (measurable_id.sub_const v).norm).indicator measurableSet_D0
  refine (lintegral_facet_le hd1 hκ hg v).trans ?_
  refine mul_le_mul_right ?_ _
  refine (lintegral_D0_le hv _ Ψ).trans (le_of_eq ?_)
  exact lintegral_rpow_indicator_eq hd1 _ hΨ

/-- The Laplace bound for the field of Definition 4.A. -/
theorem exists_laplace_bound {γ : ℝ} (hγ : InRange d γ) {q : ℝ} (hq : 0 < q) :
    ∃ C c₃ K₀ : ℝ, 0 ≤ C ∧ 0 < c₃ ∧ 0 ≤ K₀ ∧ ∀ x : Rd d, ‖x‖ ≤ 1 → ∀ r, 0 < r → r ≤ 1 / 2 → ∀ K, 0 < K →
      ∫⁻ g, ENNReal.ofReal (Real.exp (-(K * r ^ (-2 * γ ^ 2) * (gmc γ g (ball x (1 / 16 * r))).toReal))) ∂normLGFLaw d ≤
        ENNReal.ofReal C * lapJ γ (dGam d γ) q (c₃ * K) (Real.log (1 / r) + K₀) := by
  have hd3 := hγ.three_le
  have hd2 : 2 ≤ d := by omega
  have hdR := hγ.three_le_real
  have hg := hγ.gamma_sq_lt_sixteenth
  have hh : IsCovField (id : DistRd d → DistRd d) (normLGFLaw d) := IsNormalizedLGF.isCovField hd2 (normLGFLaw_spec d hd2).2.1
  obtain ⟨C, c₂, K₀, hC, hc₂, hK₀, hL⟩ := laplace_ball_le (θ := 1 / 16) hd3 hh (β := γ) (by linarith) (by linarith) (by norm_num) (by norm_num) hq
  have hc₃ : 0 < nLow d γ * (1 / 16 : ℝ) ^ d * Real.exp (((d : ℝ) - 2 * γ ^ 2) * K₀) := by
    have := nLow_pos d γ
    positivity
  exact ⟨C, _, K₀, hC, hc₃, hK₀, fun x hx r hr hr2 K hK => hL x hx r hr hr2 K hK⟩

/-- The integral (4.2) for `ψ_m`. -/
theorem lintegral_psiM_le {γ : ℝ} (hγ : InRange d γ) {q C c K₀ m : ℝ} (hc : 0 < c) (hK₀ : 0 ≤ K₀) (hm : 0 < m) (hq : 2 - theta d γ < q) :
    ∫⁻ ρ in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (ρ ^ ((d : ℝ) - 2 - γ ^ 2 + d - 1)) * psiM γ (dGam d γ) q C c K₀ m ρ ≤
      ENNReal.ofReal C * ENNReal.ofReal (Real.exp (lGam d γ * K₀) * ((resK (dGam d γ) (γ ^ 2) (lGam d γ))⁻¹ *
        ((2 - theta d γ)⁻¹ + (q - (2 - theta d γ))⁻¹) * (c * m) ^ (-(2 - theta d γ)))) := by
  have hmc : 0 < c * m := mul_pos hc hm
  have h := lintegral_lapJ_le (β := γ) (D := dGam d γ) (l := lGam d γ) (q := q) (c := c * m) (K₀ := K₀) hγ.pos (lGam_pos hγ) hmc hK₀
    (by rw [resS_eq hγ]; exact hq)
  rw [resS_eq hγ] at h
  have hexp : (d : ℝ) - 2 - γ ^ 2 + d - 1 = lGam d γ - 1 := by
    unfold lGam
    ring
  simp_rw [hexp, psiM]
  have e : ∀ ρ : ℝ, ENNReal.ofReal (ρ ^ (lGam d γ - 1)) * (ENNReal.ofReal C * lapJ γ (dGam d γ) q (c * m) (Real.log (1 / ρ) + K₀)) =
      ENNReal.ofReal C * (ENNReal.ofReal (ρ ^ (lGam d γ - 1)) * lapJ γ (dGam d γ) q (c * m) (Real.log (1 / ρ) + K₀)) := fun ρ => by ring
  simp_rw [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right h _

/-- **Proposition 4.2.** -/
theorem prop42 {γ : ℝ} (hγ : InRange d γ) (hins : InsertionInput d γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℝ, 1 ≤ m →
      ∫⁻ g, ∫⁻ N, sumClip (D0 d) N ∂pppLaw (lamM γ m g) ∂normLGFLaw d ≤ ENNReal.ofReal (C * m ^ theta d γ) := by
  have hd3 := hγ.three_le
  have hd2 : 2 ≤ d := by omega
  have hdR := hγ.three_le_real
  have hg2 := hγ.gamma_sq_lt_sixteenth
  have hth0 := hγ.theta_pos
  have hth1 := hγ.theta_lt_one
  have hprob := (normLGFLaw_spec d hd2).1
  have hh : IsCovField (id : DistRd d → DistRd d) (normLGFLaw d) := IsNormalizedLGF.isCovField hd2 (normLGFLaw_spec d hd2).2.1
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 2 - theta d γ + 1 := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; linarith
  have hqs : 2 - theta d γ < q := by rw [hq]; linarith
  obtain ⟨C, c₃, K₀, hC, hc₃, hK₀, hL⟩ := exists_laplace_bound hγ hq0
  have hc : 0 < c₃ * cE d γ := mul_pos hc₃ (cE_pos d γ)
  have hlimE : ∀ᵐ g ∂normLGFLaw d, ∃ μ, IsGMCLimit γ g μ := hh.ae_exists_isGMCLimit hd3 (by linarith)
  have hlim : ∀ᵐ g ∂normLGFLaw d, IsGMCLimit γ g (gmc γ g) := hlimE.mono fun g hg => gmc_isGMCLimit hg
  have hA := ae_ae_ae_exists_limit hd2 hins hlimE
  have hκ : γ ^ 2 ≤ (d : ℝ) - 2 := by linarith
  -- the constant
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ≥0∞, σ = (volume : Measure (Euc d)).toSphere univ := ⟨_, rfl⟩
  have hσt : σ ≠ ⊤ := hσ ▸ measure_ne_top _ _
  set A := Real.exp (3 * (γ ^ 2 * cAH d)) with hAdef
  set R₀ := Real.exp (lGam d γ * K₀) * ((resK (dGam d γ) (γ ^ 2) (lGam d γ))⁻¹ * ((2 - theta d γ)⁻¹ + (q - (2 - theta d γ))⁻¹) *
    (c₃ * cE d γ) ^ (-(2 - theta d γ))) with hR₀
  set K₁ : ℝ≥0∞ := volume (D0 d) * (ENNReal.ofReal A * (ENNReal.ofReal (2 ^ ((d : ℝ) - 1 - γ ^ 2)) * σ * (σ * (ENNReal.ofReal C * ENNReal.ofReal R₀)))) with hK₁
  have hvol : volume (D0 d) ≠ ⊤ := measure_ball_lt_top.ne
  have hK₁t : K₁ ≠ ⊤ := by
    simp only [hK₁]
    refine ENNReal.mul_ne_top hvol (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hσt)
      (ENNReal.mul_ne_top hσt (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))))
  refine ⟨K₁.toReal, ENNReal.toReal_nonneg, fun m hm1 => ?_⟩
  have hm : 0 < m := by linarith
  have hF : Measurable fun p : DistRd d × Euc d × Euc d => voidF (D0 d) (lamM γ m p.1) p.2.1 p.2.2 :=
    measurable_voidF measurableSet_D0 ((measurable_lamM γ m).comp measurable_fst) (fun _ => locPart_lamM _ _ _)
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
  have hcc : ENNReal.ofReal m * ENNReal.ofReal m ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  simp_rw [lintegral_sumClip_lamM γ m]
  rw [lintegral_const_mul' _ _ hcc, hins.two (fun g v w => voidF (D0 d) (lamM γ m g) v w) hF]
  -- the integrand in `w`
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ → ℝ≥0∞, Ψ = psiM γ (dGam d γ) q C (c₃ * cE d γ) K₀ m := ⟨_, rfl⟩
  have hΨm : Measurable Ψ := hΨ ▸ measurable_psiM
  have hI : ∫⁻ ρ in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (ρ ^ ((d : ℝ) - 2 - γ ^ 2 + d - 1)) * Ψ ρ ≤
      ENNReal.ofReal C * (ENNReal.ofReal R₀ * ENNReal.ofReal (m ^ (-(2 - theta d γ)))) := by
    rw [hΨ]
    refine (lintegral_psiM_le hγ hc hK₀ hm hqs).trans (mul_le_mul_right (le_of_eq ?_) _)
    rw [← ENNReal.ofReal_mul' (by positivity), hR₀, Real.mul_rpow hc.le hm.le]
    congr 1
    ring
  have hv_bound : ∀ᵐ v ∂(volume.restrict (D0 d)), ∫⁻ w in D0 d, ENNReal.ofReal (qDens γ v * qDens γ w * Real.exp (γ ^ 2 * covKer d v w)) *
      ∫⁻ g, voidF (D0 d) (lamM γ m (g + insF γ v + insF γ w)) v w ∂normLGFLaw d ≤
      ENNReal.ofReal A * (ENNReal.ofReal (2 ^ ((d : ℝ) - 1 - γ ^ 2)) * σ * (σ * ∫⁻ ρ in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (ρ ^ ((d : ℝ) - 2 - γ ^ 2 + d - 1)) * Ψ ρ)) := by
    filter_upwards [hA, ae_restrict_mem measurableSet_D0] with v hAv hvD
    have hvn : ‖v‖ < 1 / 4 := by simpa using hvD
    rw [hσ]
    refine lintegral_inner_le hd2 hκ hΨm hvn ?_
    have hne : ∀ᵐ w ∂(volume.restrict (D0 d)), w ≠ v := by
      refine ae_restrict_of_ae ?_
      have : NeZero d := ⟨by omega⟩
      exact compl_mem_ae_iff.2 (measure_singleton v)
    filter_upwards [hAv, ae_restrict_mem measurableSet_D0, hne] with w hAw hwD hwv
    have hwn : ‖w‖ < 1 / 4 := by simpa using hwD
    have hr : 0 < ‖w - v‖ := norm_pos_iff.2 (sub_ne_zero.2 hwv)
    have hlim' : ∀ᵐ g ∂normLGFLaw d, IsGMCLimit γ (g + insF γ v + insF γ w) (gmc γ (g + insF γ v + insF γ w)) :=
      hAw.mono fun g hg => gmc_isGMCLimit hg
    have h1 := lintegral_voidF_shift_le hd2 hm hvn hwn hwv.symm hlim hlim' hL
    rw [← hΨ] at h1
    have h2 := q_mul_q_mul_exp_le hd2 γ (by linarith : ‖v‖ ≤ 1) (by linarith : ‖w‖ ≤ 1) hwv.symm
    calc _ ≤ ENNReal.ofReal (A * ‖w - v‖ ^ (-γ ^ 2)) * ((∫⁻ x, (cylBase (D0 d) v w).indicator (fun x => Ψ ‖footPoint v w x - v‖) x) / ENNReal.ofReal (‖w - v‖ ^ 2)) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal h2) h1
      _ = _ := by
          have hA0 : 0 ≤ A := (Real.exp_pos _).le
          have e1 : ‖w - v‖ ^ (-2 - γ ^ 2) = ‖w - v‖ ^ (-γ ^ 2) * (‖w - v‖ ^ 2)⁻¹ := by
            have e0 : (-2 - γ ^ 2 : ℝ) = -γ ^ 2 + -(2 : ℝ) := by ring
            rw [e0, Real.rpow_add hr, Real.rpow_neg hr.le 2, Real.rpow_two]
          rw [e1, ENNReal.ofReal_mul hA0, ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ENNReal.ofReal_inv_of_pos (by positivity), div_eq_mul_inv]
          ring
  have hfin : ∫⁻ v in D0 d, ∫⁻ w in D0 d, ENNReal.ofReal (qDens γ v * qDens γ w * Real.exp (γ ^ 2 * covKer d v w)) *
      ∫⁻ g, voidF (D0 d) (lamM γ m (g + insF γ v + insF γ w)) v w ∂normLGFLaw d ≤ K₁ * ENNReal.ofReal (m ^ (-(2 - theta d γ))) := by
    refine (lintegral_mono_ae hv_bound).trans ?_
    rw [setLIntegral_const, hK₁, mul_comm]
    simp only [mul_assoc]
    gcongr
  refine (mul_le_mul_right hfin _).trans (le_of_eq ?_)
  have hexp : m * m * m ^ (-(2 - theta d γ)) = m ^ theta d γ := by
    have e : m * m = m ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
    rw [e, ← Real.rpow_add hm]
    congr 1
    ring
  have htr : K₁ = ENNReal.ofReal K₁.toReal := (ENNReal.ofReal_toReal hK₁t).symm
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← htr, ← hexp, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hm.le]
  ring

end GMCTilings.Normalizer
