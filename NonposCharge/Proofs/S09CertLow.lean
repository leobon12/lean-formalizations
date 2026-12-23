import NonposCharge.Checks.S10

/-!
# Corollary 10.4 (`cor:lowerunif`), uniform lower bound

(S6) with `K' = 1` for the label `(0,0)` gives the bound on `C_16`. The event concerns `(D,E)` only and is measurable (`farBad`), so (S3) with
`j = 0` transfers it to the translates by `z ∈ ℤ^d`. A decreasing intersection replaces the Borel-Cantelli lemma.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

private theorem tpos (x : ℝ) : (0 : ℝ) < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) _

/-! ### Translates -/

/-- A translate of a locally regular metric is locally regular. -/
theorem isLocallyRegular_translate {D D' : ExtMetric (Space d)} (hD : IsLocallyRegular D) (z : Space d)
    (h : ∀ x y, D' (x, y) = D (z + x, z + y)) : IsLocallyRegular D' where
  isLength x y := by
    let e : D'.Space ≃ D.Space := (Equiv.addLeft z : Space d ≃ Space d)
    have h1 := internalEDist_image_of_edist_eq e one_ne_zero ENNReal.one_ne_top
      (fun a b => by rw [one_mul]; exact (h a b).symm) univ (D'.pt x) (D'.pt y)
    rw [one_mul, image_univ, e.surjective.range_eq] at h1
    rw [← h1, h]
    exact hD.isLength (z + x) (z + y)
  escape_pos V hV ϱ hϱ := by
    refine (hD.escape_pos ((z + ·) '' V) (hV.image (continuous_const.add continuous_id)) ϱ hϱ).trans_le ?_
    refine le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_
    rw [h]
    refine (iInf₂_le (z + x) (mem_image_of_mem _ hx)).trans (iInf₂_le (z + y) fun hmem => hy fun i => ?_)
    have := hmem i
    simpa using this
  lsc_below V hV := by
    obtain ⟨r, hr, h1⟩ := hD.lsc_below ((z + ·) '' V) (hV.image (continuous_const.add continuous_id))
    refine ⟨r, hr, fun x y x₀ y₀ hx hy hx₀ hy₀ hxl hyl hlim => ?_⟩
    simp only [h] at hlim ⊢
    exact h1 (fun n => z + x n) (fun n => z + y n) (z + x₀) (z + y₀) (fun n => mem_image_of_mem _ (hx n))
      (fun n => mem_image_of_mem _ (hy n)) (mem_image_of_mem _ hx₀) (mem_image_of_mem _ hy₀)
      (tendsto_const_nhds.add hxl) (tendsto_const_nhds.add hyl) hlim

/-! ### Measurability -/

/-- `{f : ∃ p ∈ K, f(p) ≤ c}` is closed for compact `K`. -/
theorem isClosed_exists_le {F : Closeds (Space d)} {K : Set (F × F)} (hK : IsCompact K) (c : ℝ≥0∞) :
    IsClosed {f : LSCOn F | ∃ p ∈ K, f p ≤ c} := by
  refine IsSeqClosed.isClosed fun u f hu hf => ?_
  choose p hp hle using hu
  obtain ⟨q, hq, φ, hφ, hpq⟩ := hK.tendsto_subseq hp
  refine ⟨q, hq, (Appendix.EpigraphFun.le_liminf_of_tendsto (hf.comp hφ.tendsto_atTop) _ q hpq).trans ?_⟩
  exact (liminf_le_liminf (Eventually.of_forall fun n => hle (φ n))).trans (liminf_const c).le

theorem measurableSet_exists_lt {F : Closeds (Space d)} {K : Set (F × F)} (hK : IsCompact K) (c : ℝ≥0∞) :
    MeasurableSet {f : LSCOn F | ∃ p ∈ K, f p < c} := by
  have h : {f : LSCOn F | ∃ p ∈ K, f p < c} = ⋃ (r : ℚ) (_ : ((r : ℝ).toNNReal : ℝ≥0∞) < c),
      {f : LSCOn F | ∃ p ∈ K, f p ≤ ((r : ℝ).toNNReal : ℝ≥0∞)} := by
    ext f
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨p, hp, hlt⟩
      obtain ⟨r, -, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hlt
      exact ⟨r, h2, p, hp, h1.le⟩
    · rintro ⟨r, hr, p, hp, hle⟩
      exact ⟨p, hp, hle.trans_lt hr⟩
  rw [h]
  exact MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ => (isClosed_exists_le hK _).measurableSet

/-- Some pair `x ∈ C_16`, `|x-y|_∞ ≥ ϱ` has internal distance below `c` in some polycube. -/
def farBad (ϱ : ℝ) (c : ℝ≥0∞) : Set (ExtMetric (Space d)) :=
  {D | ∃ F : Polycube d, ∃ p ∈ {p : F.1 × F.1 | (p.1 : Space d) ∈ cbox (0 : Space d) 16 ∧ (p.2 : Space d) ∉ obox (p.1 : Space d) ϱ},
    D.fam F p < c}

theorem measurableSet_farBad (ϱ : ℝ) (c : ℝ≥0∞) : MeasurableSet (farBad (d := d) ϱ c) := by
  have h : farBad (d := d) ϱ c = ⋃ F : Polycube d, ExtMetric.fam ⁻¹' ((fun M : FamLSC d => M F) ⁻¹' {f : LSCOn F.1 |
      ∃ p ∈ {p : F.1 × F.1 | (p.1 : Space d) ∈ cbox (0 : Space d) 16 ∧ (p.2 : Space d) ∉ obox (p.1 : Space d) ϱ},
        f p < c}) := by
    ext D; simp [farBad]
  rw [h]
  refine MeasurableSet.iUnion fun F => measurable_fam (measurable_pi_apply F (measurableSet_exists_lt ?_ c))
  have : CompactSpace F.1 := isCompact_iff_compactSpace.1 F.isCompact
  refine IsClosed.isCompact (IsClosed.inter ?_ ?_)
  · exact (HigherDimLFPP.DGZ.isClosed_cbox _ _).preimage (continuous_subtype_val.comp continuous_fst)
  · have h2 : {p : F.1 × F.1 | (p.2 : Space d) ∉ obox (p.1 : Space d) ϱ} =
        {p : F.1 × F.1 | (p.2 : Space d) - (p.1 : Space d) ∈ obox (0 : Space d) ϱ}ᶜ := by
      ext p; simp [obox]
    change IsClosed {p : F.1 × F.1 | (p.2 : Space d) ∉ obox (p.1 : Space d) ϱ}
    rw [h2, isClosed_compl_iff]
    exact (HigherDimLFPP.DGZ.isOpen_obox _ _).preimage
      ((continuous_subtype_val.comp continuous_snd).sub (continuous_subtype_val.comp continuous_fst))

/-- For locally regular metrics `farBad` is the event of the text. -/
theorem mem_farBad_iff {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (ϱ : ℝ) (c : ℝ≥0∞) :
    D ∈ farBad ϱ c ↔ ∃ x ∈ cbox (0 : Space d) 16, ∃ y, y ∉ obox x ϱ ∧ D (x, y) < c := by
  constructor
  · rintro ⟨F, p, ⟨h1, h2⟩, h3⟩
    rw [hD.fam_apply] at h3
    exact ⟨p.1, h1, p.2, h2, (le_intDist D F p.1 p.2).trans_lt h3⟩
  · rintro ⟨x, hx, y, hy, hlt⟩
    rw [← famInf_fam hD] at hlt
    simp only [famInf, iInf_lt_iff] at hlt
    obtain ⟨F, h1, h2, h3⟩ := hlt
    exact ⟨F, (⟨x, h1⟩, ⟨y, h2⟩), ⟨hx, hy⟩, h3⟩

/-! ### The corollary -/

/-- (S6) gives the lower bound with a power of two. -/
theorem low_const {ξ q Cs C : ℝ} (hξ : 0 < ξ) (hCs : 0 < Cs) (hC : 0 < C) {l : ℕ} (hl : 1 ≤ l) {η : ℕ → Space d → ℝ}
    {x : Space d} (hη : |η l x| ≤ Cs * l) :
    (2 : ℝ) ^ (-((|ξ * q| + 1 + 2 * ξ * Cs + 2 * C) * l)) ≤ C⁻¹ * uFun ξ q η l x := by
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hlog := Real.log_two_gt_d9
  have h1 : (2 : ℝ) ^ (-(2 * ξ * Cs * l)) ≤ Real.exp (ξ * η l x) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.2 ?_
    have h2 : ξ * (-(Cs * l)) ≤ ξ * η l x := mul_le_mul_of_nonneg_left (abs_le.1 hη).1 hξ.le
    have h3 : 0 ≤ ξ * Cs * l := by positivity
    nlinarith
  have h2 : (2 : ℝ) ^ (-((|ξ * q| + 1) * l)) ≤ (2 : ℝ) ^ (-(ξ * q + 1 / 40) * (l : ℝ)) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have h4 : (ξ * q + 1 / 40) * l ≤ (|ξ * q| + 1) * l := by
      gcongr
      · exact le_abs_self _
      · norm_num
    linarith
  have h3 : (2 : ℝ) ^ (-(2 * C * l)) ≤ C⁻¹ := by
    rw [Real.rpow_neg (by norm_num)]
    refine inv_anti₀ hC ?_
    rw [Real.rpow_def_of_pos (by norm_num)]
    refine le_trans ?_ (Real.add_one_le_exp _)
    have h5 : C ≤ C * l := by nlinarith
    have h6 : 0 ≤ C * l := by positivity
    nlinarith
  calc (2 : ℝ) ^ (-((|ξ * q| + 1 + 2 * ξ * Cs + 2 * C) * l))
      = (2 : ℝ) ^ (-(2 * C * l)) * ((2 : ℝ) ^ (-((|ξ * q| + 1) * l)) * (2 : ℝ) ^ (-(2 * ξ * Cs * l))) := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
    _ ≤ _ := mul_le_mul h3 (mul_le_mul h2 h1 (tpos _).le (tpos _).le) (by positivity) (by positivity)

theorem measurable_lowNoise : Measurable fun p : Triple d => (lowNoise p.1, p.2) :=
  (measurable_pi_iff.2 fun _ => (measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd

/-- The law of the noise at the scales `(0,1]`, with other random elements, is not a point mass. (`Measure.map` of a function that is not almost
everywhere measurable is a point mass, so an identity of laws as in (S3) contains measurability.) -/
theorem map_lowNoise_ne_dirac {μ : Measure (Triple d)} (hW : IsWhiteNoise μ fun v p => p.1 v)
    (t : LowNoise d × ExtMetric (Space d) × ExtMetric (Space d)) :
    μ.map (fun p => (lowNoise p.1, p.2)) ≠ Measure.dirac t := by
  intro h
  set S : Set (ℝ × Space d) := Ioc (0 : ℝ) 1 ×ˢ Metric.ball 0 1 with hS
  have hSm : MeasurableSet S := measurableSet_Ioc.prod measurableSet_ball
  have hvol : (volume : Measure (ℝ × Space d)) S = volume (Metric.ball (0 : Space d) 1) := by
    rw [hS, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]; simp
  have hfin : (volume : Measure (ℝ × Space d)) S ≠ ∞ := by rw [hvol]; exact measure_ball_lt_top.ne
  have hpos : (volume : Measure (ℝ × Space d)) S ≠ 0 := by rw [hvol]; exact (Metric.measure_ball_pos _ _ one_pos).ne'
  set v : WhiteNoiseIndex d := indicatorConstLp 2 hSm hfin (1 : ℝ) with hv
  have hvs : v ∈ supportedNoiseVectors (d := d) (Ioc (0 : ℝ) 1 ×ˢ univ) := by
    change ∀ᵐ p ∂(volume : Measure (ℝ × Space d)), p ∉ Ioc (0 : ℝ) 1 ×ˢ univ → v p = 0
    filter_upwards [indicatorConstLp_coeFn_notMem (p := 2) (hs := hSm) (hμs := hfin) (c := (1 : ℝ))] with p hp hpn
    exact hp fun hmem => hpn ⟨hmem.1, mem_univ _⟩
  have hv0 : ‖v‖ ≠ 0 := by
    rw [hv, norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul]
    exact (Real.rpow_pos_of_pos (ENNReal.toReal_pos hpos hfin) _).ne'
  have hlaw := hW.hasLaw (fun _ : Unit => v) fun _ => 1
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, one_smul] at hlaw
  have hs : (‖v‖ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (by positivity)).ne'
  have := nullSingletonClass_gaussianReal (μ := 0) hs
  have h1 : μ {p | p.1 v = t.1 ⟨v, hvs⟩} = 0 := by
    have h2 : μ {p | p.1 v = t.1 ⟨v, hvs⟩} = μ.map (fun p => p.1 v) {t.1 ⟨v, hvs⟩} :=
      (Measure.map_apply (hW.measurable v) (measurableSet_singleton _)).symm
    rw [h2, hlaw.map_eq, measure_singleton]
  have hcm : Measurable fun s : LowNoise d × ExtMetric (Space d) × ExtMetric (Space d) => s.1 ⟨v, hvs⟩ :=
    (measurable_pi_apply _).comp measurable_fst
  have h3 := congrArg (fun ν => ν ((fun s => s.1 ⟨v, hvs⟩) ⁻¹' {t.1 ⟨v, hvs⟩})) h
  simp only [Measure.map_apply measurable_lowNoise (hcm (measurableSet_singleton _)),
    Measure.dirac_apply' _ (hcm (measurableSet_singleton _))] at h3
  change μ {p | p.1 v = t.1 ⟨v, hvs⟩} = _ at h3
  rw [h1] at h3
  simp at h3

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {O : Type*}

theorem labelMet_zero {κ : ℕ → PosReal} (hκ : κ 0 = 1) {P : Measure (Triple d)} (S : Setup K P) (p : Triple d)
    (D : ExtMetric (Space d)) (x y : Space d) : labelMet ξ κ (S.levels p) D 0 0 (x, y) = D (x, y) := by
  have h0 : S.levels p 0 0 = 0 := by simpa [Setup.levels] using S.band_self 0 0 p
  rw [labelMet_apply, h0, hκ]
  simp

theorem zoomMet_zero {κ : PosReal} (hκ : κ = 1) {P : Measure (Triple d)} (S : Setup K P) (p : Triple d)
    {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (z x y : Space d) :
    zoomMet ξ κ (fun x => S.H 0 (0 : ℕ) x p) z 0 D (x, y) = D (z + x, z + y) := by
  have h0 : (fun x => Real.exp (-ξ * S.H 0 (0 : ℕ) x p)) = fun _ => (1 : ℝ) := by
    funext x
    have : S.H 0 (0 : ℕ) x p = 0 := by simpa using S.band_self 0 x p
    rw [this, mul_zero, Real.exp_zero]
  rw [zoomMet, affMet_apply, h0, hD.weylMet_apply continuous_const (fun _ => one_pos), weyl_const D hD.isLength one_pos, hκ]
  simp [twoPow]

/-- **Corollary 10.4** (`cor:lowerunif`), uniform lower bound. -/
theorem uniform_lower_bound (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (A : ScaleData d O)
    (hA : IsScaleFamily K ξ A) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ ω : O, ∀ᵐ p ∂A.law ω, ∀ V : Set (Space d), IsCompact V → ∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l →
      ∀ x ∈ V, ∀ y, y ∉ obox x ((2 : ℝ) ^ (2 - (l : ℝ))) →
        ENNReal.ofReal ((2 : ℝ) ^ (-(C₂ * l))) ≤ p.2.1 (x, y) ∧ ENNReal.ofReal ((2 : ℝ) ^ (-(C₂ * l))) ≤ p.2.2 (x, y) := by
  obtain ⟨Cs, hCs, h6⟩ := hA.bounds
  obtain ⟨C, hC, h6⟩ := h6 1 le_rfl
  have hqa := abs_nonneg (ξ * charge K ξ)
  set C₂ := |ξ * charge K ξ| + 1 + 2 * ξ * Cs + 2 * C with hC₂
  refine ⟨C₂, by positivity, fun ω => ?_⟩
  obtain ⟨V⟩ := hA.nonempty_field ω
  have := hA.isProbabilityMeasure ω
  have hkD : A.kD 0 ω = 1 := (hA.cocycle _ (Or.inl rfl)).1 ω
  have hkE : A.kE 0 ω = 1 := (hA.cocycle _ (Or.inr rfl)).1 ω
  -- the bad events for `(D,E)`
  set B : ℕ → Set (ExtMetric (Space d)) := fun J => ⋃ (l : ℕ) (_ : J ≤ l),
    farBad ((2 : ℝ) ^ (2 - (l : ℝ))) (ENNReal.ofReal ((2 : ℝ) ^ (-(C₂ * l)))) with hB
  have hBm : ∀ J, MeasurableSet (B J) := fun J =>
    MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun _ => measurableSet_farBad _ _
  set M : ℕ → Set (LowNoise d × ExtMetric (Space d) × ExtMetric (Space d)) := fun J =>
    {t | t.2.1 ∈ B J ∨ t.2.2 ∈ B J} with hM
  have hMm : ∀ J, MeasurableSet (M J) := fun J =>
    ((measurable_fst.comp measurable_snd) (hBm J)).union ((measurable_snd.comp measurable_snd) (hBm J))
  have hlow := measurable_lowNoise (d := d)
  -- (S6)
  have hbad : ∀ J : ℕ, 1 ≤ J → A.law ω {p | (lowNoise p.1, p.2) ∈ M J} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(1 * (J : ℝ)))) := by
    intro J hJ
    refine (measure_mono_ae ?_).trans (h6 ω V 0 J hJ)
    filter_upwards [hA.regular ω] with p hreg hp hgood
    have key : ∀ (D : ExtMetric (Space d)) (κ : ℕ → PosReal), κ 0 = 1 → IsLocallyRegular D →
        (∀ l : ℕ, J ≤ l → ∀ x ∈ cbox (0 : Space d) 16, ∀ y, y ∉ obox x ((2 : ℝ) ^ (2 - (l : ℝ))) →
          ENNReal.ofReal (C⁻¹ * uFun ξ (charge K ξ) (labelEta (V.1.levels p) 0 0) l x) ≤
            labelMet ξ κ (V.1.levels p) D 0 0 (x, y)) → D ∉ B J := by
      intro D κ hκ hD h1 hmem
      simp only [hB, mem_iUnion] at hmem
      obtain ⟨l, hl, hmem⟩ := hmem
      obtain ⟨x, hx, y, hy, hlt⟩ := (mem_farBad_iff hD _ _).1 hmem
      have h2 := h1 l hl x hx y hy
      rw [labelMet_zero hκ] at h2
      refine absurd (h2.trans_lt hlt) (not_lt.2 (ENNReal.ofReal_le_ofReal (low_const hξ hCs hC (hJ.trans hl) ?_)))
      have h3 := (hgood l hl).1.1 x (cbox_mono 0 (by norm_num) hx)
      rwa [Real.sqrt_one, mul_one] at h3
    rcases hp with hp | hp
    · exact key _ (A.kD · ω) hkD hreg.1 (fun l hl x hx y hy => ((hgood l hl).2 x hx y hy).1) hp
    · exact key _ (A.kE · ω) hkE hreg.2 (fun l hl x hx y hy => ((hgood l hl).2 x hx y hy).2) hp
  -- (S3) with `j = 0`
  have hz : ∀ z : Zd d, ∀ᵐ p ∂A.law ω, ∃ J : ℕ, ∀ l : ℕ, J ≤ l → ∀ x ∈ cbox (latPt 1 z) 16, ∀ y,
      y ∉ obox x ((2 : ℝ) ^ (2 - (l : ℝ))) → ENNReal.ofReal ((2 : ℝ) ^ (-(C₂ * l))) ≤ p.2.1 (x, y) ∧
        ENNReal.ofReal ((2 : ℝ) ^ (-(C₂ * l))) ≤ p.2.2 (x, y) := by
    intro z
    have h3 := (hA.scaling ω V 0 (latPt 1 z) ⟨0, z, by simp⟩).2
    set X : Triple d → LowNoise d × ExtMetric (Space d) × ExtMetric (Space d) := fun p =>
      (zoomNoise (latPt 1 z) 0 p.1, zoomMet ξ (A.kD 0 ω) (fun x => V.1.H 0 (0 : ℕ) x p) (latPt 1 z) 0 p.2.1,
        zoomMet ξ (A.kE 0 ω) (fun x => V.1.H 0 (0 : ℕ) x p) (latPt 1 z) 0 p.2.2) with hX
    change (A.law ω).map X = (A.law ω).map fun p => (lowNoise p.1, p.2) at h3
    have hXm : AEMeasurable X (A.law ω) := by
      by_contra hn
      rw [Measure.map_of_not_aemeasurable_of_ne_zero hn (IsProbabilityMeasure.ne_zero _)] at h3
      exact map_lowNoise_ne_dirac (hA.noise ω) _ h3.symm
    have h4 : ∀ J : ℕ, 1 ≤ J → A.law ω {p | X p ∈ M J} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(1 * (J : ℝ)))) := fun J hJ => by
      have h5 : A.law ω {p | X p ∈ M J} = (A.law ω).map X (M J) := (Measure.map_apply_of_aemeasurable hXm (hMm J)).symm
      rw [h5, h3, Measure.map_apply hlow (hMm J)]
      exact hbad J hJ
    have h5 : A.law ω {p | ∀ J : ℕ, 1 ≤ J → X p ∈ M J} = 0 := by
      have hlim : Tendsto (fun J : ℕ => ENNReal.ofReal (C * (2 : ℝ) ^ (-(1 * (J : ℝ))))) atTop (𝓝 0) := by
        have h6 : Tendsto (fun J : ℕ => C * (1 / 2 : ℝ) ^ J) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul C
        have h7 := ENNReal.tendsto_ofReal h6
        rw [ENNReal.ofReal_zero] at h7
        refine h7.congr fun J => ?_
        rw [one_mul, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
      refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
      filter_upwards [eventually_ge_atTop 1] with J hJ
      exact (measure_mono (t := {p | X p ∈ M J}) fun p (hp : ∀ J : ℕ, 1 ≤ J → X p ∈ M J) => hp J hJ).trans (h4 J hJ)
    have h6 : ∀ᵐ p ∂A.law ω, ¬ ∀ J : ℕ, 1 ≤ J → X p ∈ M J := measure_eq_zero_iff_ae_notMem.1 h5
    filter_upwards [h6, hA.regular ω] with p hp hreg
    push Not at hp
    obtain ⟨J, -, hJ⟩ := hp
    simp only [hM, mem_ofPred_eq, not_or] at hJ
    have key : ∀ (D : ExtMetric (Space d)) (κ : PosReal), κ = 1 → IsLocallyRegular D →
        zoomMet ξ κ (fun x => V.1.H 0 (0 : ℕ) x p) (latPt 1 z) 0 D ∉ B J → ∀ l : ℕ, J ≤ l → ∀ x ∈ cbox (latPt 1 z) 16, ∀ y,
          y ∉ obox x ((2 : ℝ) ^ (2 - (l : ℝ))) → ENNReal.ofReal ((2 : ℝ) ^ (-(C₂ * l))) ≤ D (x, y) := by
      intro D κ hκ hD hn l hl x hx y hy
      have ht := zoomMet_zero (ξ := ξ) hκ V.1 p hD (latPt 1 z)
      by_contra hlt
      refine hn (mem_iUnion₂.2 ⟨l, hl, (mem_farBad_iff (isLocallyRegular_translate hD _ ht) _ _).2
        ⟨x - latPt 1 z, fun i => by simpa using hx i, y - latPt 1 z, fun hmem => hy fun i => by simpa using hmem i, ?_⟩⟩)
      rw [ht, add_sub_cancel, add_sub_cancel]
      exact not_le.1 hlt
    exact ⟨J, fun l hl x hx y hy => ⟨key _ _ hkD hreg.1 hJ.1 l hl x hx y hy, key _ _ hkE hreg.2 hJ.2 l hl x hx y hy⟩⟩
  filter_upwards [ae_all_iff.2 hz] with p hp W hW
  choose J hJ using hp
  obtain ⟨T, hT⟩ := hW.elim_finite_subcover (fun z : Zd d => obox (latPt 1 z) 16)
    (fun z => HigherDimLFPP.DGZ.isOpen_obox _ _) fun x _ => mem_iUnion.2 ⟨fun i => round (x i), fun i => by
      have h1 := abs_sub_round (x i)
      rw [HigherDimLFPP.DGZ.latPt_apply, one_mul]; linarith⟩
  refine ⟨T.sup J, fun l hl x hx y hy => ?_⟩
  obtain ⟨z, hzT, hxz⟩ := mem_iUnion₂.1 (hT hx)
  exact hJ z l ((Finset.le_sup hzT).trans hl) x (HigherDimLFPP.DGZ.obox_subset_cbox _ _ hxz) y hy

end NonposCharge.Proofs
