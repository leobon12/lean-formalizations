import PositiveQMetric.Interfaces.I03
import PositiveQMetric.Interfaces.I02Reference

/-!
# I03: the sharp-to-pinned inputs from IF-02's field comparison

**Depends on IF-02's modules `I02FieldError` and `I02Reference`** (Lemma 2.6
with the pinning (2.3) for the actual pinned convolution, at every real
cutoff, on any fixed box; and SV-02.12 at the reference geometry).

* `i03_pointIdent_holds : S04PointExponentIdentificationInput p` — SV-04.12
  (`Qp = Q`), from IF-02's `i02_referenceComparison` and `i02_exponent`.
* `i03_pinning_holds : S02PinnedAnnularComparisonInput p` — the pinned annular
  comparison, from IF-02's `i02_field_error` on a box containing the annulus,
  the `|ξ|`-log-Lipschitz property of the crossing, Gaussian concentration of
  the sharp crossing, and the identification of the assembly's extended
  crossing quantile with the real lower quantile of the actual crossing.
* `i03_holds_of_prop62` — I03 conditional only on Proposition 6.2.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal
open HigherDimLFPP HigherDimLFPP.Conc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (cbox obox)

namespace PositiveQMetric.Interfaces

open Assembly

/-! ### SV-04.12 from IF-02 -/

/-- The dyadic physical scales tend to zero. -/
theorem i03_dyadicScale_tendsto :
    Tendsto (fun n : ℕ => dyadicScale (n : ℝ≥0)) atTop smallScales := by
  apply tendsto_comap_iff.mpr
  have h : Tendsto (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine h.congr fun n => ?_
  change ((2 : ℝ)⁻¹) ^ n = (2 : ℝ) ^ (-((n : ℝ≥0) : ℝ))
  rw [NNReal.coe_natCast, Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]

/-- **SV-04.12, `Qp = Q`, proved** from IF-02's reference comparison and I02. -/
theorem i03_pointIdent_holds (p : Parameters) : S04PointExponentIdentificationInput p := by
  intro K Ω _ P W Y hY γ hγ
  have hξ := p.ξ.2
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨γ₀, hγ₀⟩ := sharp_point_quantile_tendsto p.dimension K hξ
  have hγeq : γ = γ₀ := tendsto_nhds_unique hγ (hγ₀ (q := 1 / 2) (by norm_num) (by norm_num) hY).2
  -- a real-time sharp model
  obtain ⟨W₀, hW₀⟩ := HigherDimLFPP.exists_isWhiteNoise p.d
  choose H₀ hH₀ using fun t : ℝ≥0 => exists_sharpVersion hW₀ K t
  have hY₀ := i03_dyadicRealization hW₀ hH₀
  have hlim₀ := (hγ₀ (q := 1 / 2) (by norm_num) (by norm_num) hY₀).2
  obtain ⟨C, hC, hcomp⟩ := i02_referenceComparison p K
  have hcmp := hcomp hW₀ H₀ hH₀
  -- the pinned normalizer along dyadic scales has the sharp limit
  have herr : ∀ n : ℕ, |Real.log (a p (dyadicScale (n : ℝ≥0))) -
      Real.log (LQGMetric.lowerQuantile (LQGDimension.ExistAsm.stdP.map fun ω =>
        HigherDimLFPP.lfppDistance p.d p.ξ.1 (fun z => H₀ (n : ℝ≥0) z ω)) 2⁻¹)| ≤
      C * Real.sqrt ((n : ℝ) + 1) := by
    intro n
    have h := hcmp (n : ℝ≥0) 0 (by simp) (by simp)
    have he : (⟨((n : ℝ≥0) : ℝ) + 0, by simp⟩ : ℝ≥0) = (n : ℝ≥0) :=
      NNReal.eq (by change ((n : ℝ≥0) : ℝ) + 0 = ((n : ℝ≥0) : ℝ); rw [add_zero])
    rw [he, abs_sub_comm, NNReal.coe_natCast] at h
    exact h
  have hA : Tendsto (fun n : ℕ => Real.log (a p (dyadicScale (n : ℝ≥0))) / Real.log 2 / n)
      atTop (𝓝 γ₀) := normalized_limit_of_sqrt_log_error herr hlim₀
  have hB : Tendsto (fun n : ℕ => Real.log (a p (dyadicScale (n : ℝ≥0))) / Real.log 2 / n)
      atTop (𝓝 (-χ p)) := by
    have h := (i02_exponent p).comp i03_dyadicScale_tendsto
    refine (h.neg).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Function.comp_apply]
    change -(Real.log (a p (dyadicScale (n : ℝ≥0))) /
      Real.log ((2 : ℝ) ^ (-((n : ℝ≥0) : ℝ)))) = _
    rw [NNReal.coe_natCast, Real.log_rpow (by norm_num)]
    field_simp
  have hγχ : γ₀ = -χ p := tendsto_nhds_unique hA hB
  rw [hγeq, hγχ]
  dsimp only [χ]
  field_simp
  ring

/-! ### The assembly's crossing and its extended quantile -/

/-- Every point of the `ℓ^∞` sphere of positive radius is a frontier point of
the open cube. -/
theorem i03_lsph_subset_frontier {d : ℕ} (c : Space d) {r : ℝ} (hr : 0 < r) :
    lsph c r ⊆ frontier (box r c) := by
  intro x hx
  change x ∈ frontier (HigherDimLFPP.DGZ.obox c r)
  rw [(HigherDimLFPP.DGZ.isOpen_obox c r).frontier_eq]
  refine ⟨?_, hx.2⟩
  have hseg : Tendsto (fun s : ℝ => c + s • (x - c)) (𝓝[<] 1) (𝓝 x) := by
    have : Tendsto (fun s : ℝ => c + s • (x - c)) (𝓝 1) (𝓝 (c + (1 : ℝ) • (x - c))) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto 1
    rw [one_smul, add_sub_cancel] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hseg ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs i
  have hxi := hx.1 i
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, add_sub_cancel_left,
    abs_mul, abs_of_pos hs.1]
  calc s * |x i - c i| ≤ s * r := mul_le_mul_of_nonneg_left hxi hs.1.le
    _ < r := by nlinarith [hs.2]

/-- The assembly's crossing is exactly the real annular crossing of the
mollified field. -/
theorem i03_crossing_eq (p : Parameters) (ε : Scale) (A : Annulus p.d)
    (h : Distribution p.d) :
    crossing p ε A h = ENNReal.ofReal (acrossDist p.ξ.1 (mollify p.ρ ε h)
      A.center A.outer.1 A.inner.1) := by
  have hd : 0 < p.d := by have := p.dimension; omega
  refine le_antisymm ?_ (i03_across_le_crossing p ε A h)
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  have hne : ((fun q : Space p.d × Space p.d =>
      lfppDistOn p.ξ.1 (mollify p.ρ ε h) univ q.1 q.2) ''
        (lsph A.center A.inner.1 ×ˢ lsph A.center A.outer.1)).Nonempty :=
    ((lsph_nonempty hd A.center A.inner.2.le).prod
      (lsph_nonempty hd A.center A.outer.2.le)).image _
  have hlt : acrossDist p.ξ.1 (mollify p.ρ ε h) A.center A.outer.1 A.inner.1 <
      acrossDist p.ξ.1 (mollify p.ρ ε h) A.center A.outer.1 A.inner.1 + η :=
    lt_add_of_pos_right _ (by exact_mod_cast hη)
  obtain ⟨_, ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩, hxy⟩ := exists_lt_of_csInf_lt hne hlt
  unfold crossing
  refine (iInf_le_of_le x (iInf_le_of_le (i03_lsph_subset_frontier _ A.inner.2 hx)
    (iInf_le_of_le y (iInf_le_of_le (i03_lsph_subset_frontier _ A.outer.2 hy) le_rfl)))).trans ?_
  change weightedDistanceIn p.ξ.1 (mollify p.ρ ε h) univ x y ≤ _
  rw [weightedDistanceIn_eq_ofReal p.ξ.1 (continuous_mollify p.ρ ε h) (pcwJoined_univ x y)]
  calc ENNReal.ofReal (lfppDistOn p.ξ.1 (mollify p.ρ ε h) univ x y)
      ≤ ENNReal.ofReal (acrossDist p.ξ.1 (mollify p.ρ ε h) A.center A.outer.1 A.inner.1 + η) :=
        ENNReal.ofReal_le_ofReal hxy.le
    _ = _ := by
        rw [ENNReal.ofReal_add (acrossDist_pos hd (continuous_mollify p.ρ ε h)
          A.inner.2.le A.lt).le η.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- The extended lower quantile of `ofReal ∘ S` is `ofReal` of the real lower
quantile of `S`. -/
theorem i03_ennQuantile_ofReal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (S : Ω → ℝ) (hS : Measurable S) (hSpos : ∀ ω, 0 < S ω)
    {q : ℝ≥0∞} (hq0 : 0 < q) (hq1 : q < 1) :
    sInf {m : ℝ≥0∞ | q ≤ P {ω | ENNReal.ofReal (S ω) ≤ m}} =
      ENNReal.ofReal (LQGMetric.lowerQuantile (P.map S) q) := by
  have : IsProbabilityMeasure (P.map S) :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).mpr inferInstance
  have hSq : 0 < LQGMetric.lowerQuantile (P.map S) q :=
    lowerQuantile_map_pos hS.aemeasurable (ae_of_all _ hSpos) hq0 hq1
  apply le_antisymm
  · refine sInf_le ?_
    have hqS : q ≤ P {ω | S ω ≤ LQGMetric.lowerQuantile (P.map S) q} := by
      have hh := (LQGMetric.le_measure_Iic_iff_lowerQuantile_le
        (μ := P.map S) hq0 hq1).mpr le_rfl
      rw [Measure.map_apply hS measurableSet_Iic] at hh
      exact hh
    exact hqS.trans (measure_mono fun ω hω => ENNReal.ofReal_le_ofReal hω)
  · refine le_sInf fun m hm => ?_
    by_cases hmtop : m = ∞
    · simp [hmtop]
    apply (ENNReal.ofReal_le_iff_le_toReal hmtop).mpr
    apply (LQGMetric.le_measure_Iic_iff_lowerQuantile_le hq0 hq1).mp
    rw [Measure.map_apply hS measurableSet_Iic]
    exact hm.trans (measure_mono fun ω hω =>
      (ENNReal.ofReal_le_iff_le_toReal hmtop).mp hω)

/-! ### Lemma 2.6 with pinning on the annulus -/

/-- The level constant of the quantile transfer. -/
def i03LevelConst (q : ℝ) : ℝ :=
  quantileConst (q / 2) + quantileConst ((1 + q) / 2) + 2 * quantileConst q

theorem i03LevelConst_nonneg (q : ℝ) : 0 ≤ i03LevelConst q := by
  unfold i03LevelConst
  have := quantileConst_nonneg (q / 2)
  have := quantileConst_nonneg ((1 + q) / 2)
  have := quantileConst_nonneg q
  positivity

/-- A random continuous field that is within `T` of the sharp field at time
`n+1` on the closed outer cube, outside probability `min q (1-q)/8`, has
fixed-level crossing log quantile within `ξT + ξ√((n+1)log 2)·F` of the sharp
one (Gaussian concentration of the sharp crossing, SV-04.3). -/
theorem i03_transfer_to_base {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ)
    (c : Space d) {r R : ℝ} (hr : 0 < r) (hrR : r < R) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (n : ℕ) {Y : Space d → Ω → ℝ}
    (hYv : IsBandVersion P W K.1 ((2 : ℝ) ^ (-((n : ℝ) + 1))) 1 Y)
    {X : Space d → Ω → ℝ} (hXc : ∀ ω, Continuous fun z => X z ω)
    (hXm : ∀ z, Measurable (X z)) {T : ℝ} (hT : 0 ≤ T)
    (hbad : P {ω | ∃ z ∈ cbox c R, T < |X z ω - Y z ω|} ≤
      ENNReal.ofReal (min q (1 - q) / 8)) :
    |Real.log (LQGMetric.lowerQuantile
        (P.map fun ω => acrossDist ξ (fun z => X z ω) c R r) (ENNReal.ofReal q)) -
      Real.log (LQGMetric.lowerQuantile
        (P.map fun ω => acrossDist ξ (fun z => Y z ω) c R r) (ENNReal.ofReal q))| ≤
      ξ * T + ξ * Real.sqrt (((n : ℝ) + 1) * Real.log 2) * i03LevelConst q := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hd0 : 0 < d := by omega
  let Φ : (Space d → ℝ) → ℝ := fun φ => acrossDist ξ φ c R r
  have hLip : ∀ φ ψ : Space d → ℝ, Continuous φ → Continuous ψ → ∀ A : ℝ, 0 ≤ A →
      (∀ z ∈ cbox c R, |φ z - ψ z| ≤ A) → |Real.log (Φ φ) - Real.log (Φ ψ)| ≤ |ξ| * A :=
    isSupLipschitzOn_log_acrossDist ξ c hrR
  have hpos : ∀ φ : Space d → ℝ, Continuous φ → 0 < Φ φ :=
    fun φ hφ => acrossDist_pos hd0 hφ hr.le hrR
  let ε := min q (1 - q) / 8
  have hε : 0 < ε := div_pos (lt_min hq0 (sub_pos.mpr hq1)) (by norm_num)
  have hεq : ε ≤ q / 8 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hεq' : ε ≤ (1 - q) / 8 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hmX : Measurable fun ω => Φ fun z => X z ω := measurable_acrossDist hXc hXm ξ c R r
  have hmY : Measurable fun ω => Φ fun z => Y z ω :=
    measurable_acrossDist (fun ω => hYv.continuous ω) (fun z => hYv.measurable z) ξ c R r
  let bad := {ω | ∃ z ∈ cbox c R, T < |X z ω - Y z ω|}
  have hlogs : ∀ ω ∉ bad,
      |Real.log (Φ fun z => X z ω) - Real.log (Φ fun z => Y z ω)| ≤ ξ * T := by
    intro ω hω
    have hh := hLip _ _ (hXc ω) (hYv.continuous ω) T hT (fun z hz => ?_)
    · simpa only [abs_of_pos hξ] using hh
    · exact le_of_not_gt fun h => hω ⟨z, hz, h⟩
  let σ := ξ * Real.sqrt (((n : ℝ) + 1) * Real.log 2)
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hσsq : σ ^ 2 = ξ ^ 2 * (((n : ℝ) + 1) * Real.log 2) := by
    dsimp [σ]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hlogb : Real.log (1 / (2 : ℝ) ^ (-((n : ℝ) + 1))) = ((n : ℝ) + 1) * Real.log 2 := by
    rw [one_div, ← Real.rpow_neg (by norm_num), neg_neg, Real.log_rpow (by norm_num)]
  have htail : ∀ t : ℝ, 0 ≤ t → P {ω | t ≤ |Real.log (Φ fun z => Y z ω) -
      ∫ ω, Real.log (Φ fun z => Y z ω) ∂P|} ≤
      ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * σ ^ 2))) := by
    intro t ht
    have hh := measure_abs_log_sub_ge_le_of_logLipschitz K.2 hW (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
        have := Nat.cast_nonneg (α := ℝ) n; linarith)) hYv
      (isCompact_cbox c R) ξ hLip ht
    have hden : 2 * ξ ^ 2 * (((n : ℝ) + 1) * Real.log 2) = 2 * σ ^ 2 := by
      rw [hσsq]; ring
    rw [hlogb, hden] at hh
    exact hh
  have he := e22_log_quantile_cutoff_transfer hmX.aemeasurable hmY.aemeasurable
    (ae_of_all _ fun ω => hpos _ (hXc ω))
    (ae_of_all _ fun ω => hpos _ (hYv.continuous ω))
    hbad (mul_nonneg hξ.le hT)
    (fun ω hω => ?_) (fun ω hω => ?_)
    (p := ENNReal.ofReal q) (lo := ENNReal.ofReal (q / 2))
    (hi := ENNReal.ofReal ((1 + q) / 2))
    (ENNReal.ofReal_pos.mpr hq0) (ENNReal.ofReal_lt_one.mpr hq1)
    (ENNReal.ofReal_pos.mpr (by positivity)) (ENNReal.ofReal_lt_one.mpr (by linarith))
    (ENNReal.ofReal_pos.mpr (by linarith)) (ENNReal.ofReal_lt_one.mpr (by linarith))
    (by rw [← ENNReal.ofReal_add hq0.le hε.le]; exact ENNReal.ofReal_le_ofReal (by linarith))
    (by rw [← ENNReal.ofReal_add (by positivity) hε.le];
        exact (ENNReal.ofReal_lt_ofReal_iff hq0).mpr (by linarith))
    hσ htail
  · have he' : |Real.log (LQGMetric.lowerQuantile (P.map fun ω => Φ fun z => X z ω)
          (ENNReal.ofReal q)) -
        Real.log (LQGMetric.lowerQuantile (P.map fun ω => Φ fun z => Y z ω)
          (ENNReal.ofReal q))| ≤ ξ * T + σ * i03LevelConst q := by
      simpa only [i03LevelConst, ENNReal.toReal_ofReal (show 0 ≤ q / 2 by positivity),
        ENNReal.toReal_ofReal (show 0 ≤ (1 + q) / 2 by linarith),
        ENNReal.toReal_ofReal hq0.le] using he
    exact he'
  · have hh := (abs_le.mp (hlogs ω hω)).2
    have he := Real.exp_le_exp.mpr hh
    rw [Real.exp_sub, Real.exp_log (hpos _ (hXc ω)),
      Real.exp_log (hpos _ (hYv.continuous ω))] at he
    exact (div_le_iff₀ (hpos _ (hYv.continuous ω))).mp he
  · have hh := (abs_le.mp (hlogs ω hω)).1
    have he := Real.exp_le_exp.mpr hh
    rw [Real.exp_sub, Real.exp_log (hpos _ (hXc ω)),
      Real.exp_log (hpos _ (hYv.continuous ω))] at he
    exact (le_div_iff₀ (hpos _ (hYv.continuous ω))).mp he

/-- The pinned annular crossing quantile of the assembly, at physical scale
`2^{-t}`, is the real lower quantile of the crossing of the mollified pinned
field on any white-noise space carrying F-0's source field. -/
theorem i03_crossingQuantile_eq_coupled (p : Parameters) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {hf : Ω → Distribution p.d}
    (hh : HigherDimLQGMetric.IsNormalizedLGF hf P) (ε : Scale) (A : Annulus p.d)
    {q : ℝ≥0∞} (hq0 : 0 < q) (hq1 : q < 1) :
    (Assembly.crossingQuantile p ε A q).toReal =
      LQGMetric.lowerQuantile (P.map fun ω => acrossDist p.ξ.1 (mollify p.ρ ε (hf ω))
        A.center A.outer.1 A.inner.1) q := by
  have hd : 0 < p.d := by have := p.dimension; omega
  have hlaw : P.map hf = HigherDimLQGMetric.normLGFLaw p.d :=
    wholeSpaceLaw_bridge ⟨p.d, p.dimension⟩ P hh
  have hfm : Measurable hf := hh.1.measurable
  let S : Distribution p.d → ℝ := fun h =>
    acrossDist p.ξ.1 (mollify p.ρ ε h) A.center A.outer.1 A.inner.1
  have hm : ∀ z, Measurable fun h : Distribution p.d => mollify p.ρ ε h z :=
    fun z => HigherDimLQGMetric.measurable_distOn_apply (mollifierTest p.ρ ε z)
  have hS : Measurable S := measurable_acrossDist
    (continuous_mollify p.ρ ε) hm p.ξ.1 A.center A.outer.1 A.inner.1
  have hSpos : ∀ ω, 0 < S (hf ω) := fun ω =>
    acrossDist_pos hd (continuous_mollify p.ρ ε (hf ω)) A.inner.2.le A.lt
  have hset : ∀ m : ℝ≥0∞, HigherDimLQGMetric.normLGFLaw p.d {h | crossing p ε A h ≤ m} =
      P {ω | ENNReal.ofReal (S (hf ω)) ≤ m} := by
    intro m
    have hms : MeasurableSet {h : Distribution p.d | ENNReal.ofReal (S h) ≤ m} :=
      measurableSet_le (ENNReal.measurable_ofReal.comp hS) measurable_const
    simp only [i03_crossing_eq]
    rw [← hlaw, Measure.map_apply hfm hms]
    rfl
  unfold Assembly.crossingQuantile
  simp only [hset]
  have hqpos : 0 < LQGMetric.lowerQuantile (P.map fun ω => S (hf ω)) q :=
    lowerQuantile_map_pos (D := fun ω => S (hf ω)) (hS.comp hfm).aemeasurable
      (ae_of_all _ hSpos) hq0 hq1
  rw [i03_ennQuantile_ofReal P (fun ω => S (hf ω)) (hS.comp hfm) hSpos hq0 hq1,
    ENNReal.toReal_ofReal hqpos.le]

/-- **The pinned annular comparison, proved** (from IF-02's `i02_field_error`):
Lemma 2.6 with the pinning (2.3), applied only on the closed outer cube of the
annulus, shifts fixed-level crossing log quantiles by `O(√(t+1))` at every
real cutoff time. -/
theorem i03_pinning_holds (p : Parameters) : S02PinnedAnnularComparisonInput p := by
  intro Ω _ P W K H hW hH A q hq0 hq1
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hd3 := p.dimension
  have : NeZero p.d := ⟨by omega⟩
  have hd2 : 2 ≤ p.d := by omega
  have hξ := p.ξ.2
  have hqtop : q ≠ ∞ := (hq1.trans ENNReal.one_lt_top).ne
  have hr0 : 0 < q.toReal := ENNReal.toReal_pos hq0.ne' hqtop
  have hr1 : q.toReal < 1 := by
    have := (ENNReal.toReal_lt_toReal hqtop ENNReal.one_ne_top).mpr hq1
    simpa using this
  obtain ⟨F, g, hF, -, hg, hpp, hh⟩ := exists_source_field hd2 hW K
  let hf := spherePinnedField F g
  let c := A.center
  let r := A.inner.1
  let R := A.outer.1
  have hr : 0 < r := A.inner.2
  have hrR : r < R := A.lt
  let R₀ := ‖c‖ + R
  have hbox : ∀ z ∈ cbox c R, z ∈ HigherDimLFPP.Osc.box (0 : Space p.d) R₀ := by
    intro z hz i
    have hci : |c i| ≤ ‖c‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le c i
    have hzi := hz i
    have htri : |z i| ≤ |z i - c i| + |c i| := by
      simpa using abs_add_le (z i - c i) (c i)
    simp only [PiLp.zero_apply, sub_zero]
    linarith
  obtain ⟨B, K₀, l, c', hB, hK₀, hl, hc', hpin, hsharp⟩ :=
    i02_field_error hd2 hW K p.ρ hF hg hpp H hH (R := R₀)
      (add_nonneg (norm_nonneg _) A.outer.2.le)
  let ε₀ := min q.toReal (1 - q.toReal) / 8
  have hε₀ : 0 < ε₀ := div_pos (lt_min hr0 (sub_pos.mpr hr1)) (by norm_num)
  obtain ⟨Aa, hAa, hlev⟩ := i02_choose_level hK₀ hl hc' hε₀
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hF0 := i03LevelConst_nonneg q.toReal
  refine ⟨2 * (p.ξ.1 * (B + 5 * Aa) + p.ξ.1 * Real.sqrt (Real.log 2) * i03LevelConst q.toReal),
    by positivity, fun t => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊(t : ℝ)⌋₊ := ⟨_, rfl⟩
  have hn1 : (n : ℝ) ≤ t := hn ▸ Nat.floor_le t.2
  have hn2 : (t : ℝ) < n + 1 := hn ▸ Nat.lt_floor_add_one _
  have hsq0 : 0 ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_nonneg _
  let T := (B + 5 * Aa) * Real.sqrt ((n : ℝ) + 1)
  have hT : 0 ≤ T := by positivity
  have hthr : T = B * Real.sqrt ((n : ℝ) + 1) + 5 * (Aa * Real.sqrt ((n : ℝ) + 1)) := by
    dsimp [T]; ring
  have hs : 0 ≤ Aa * Real.sqrt ((n : ℝ) + 1) := by positivity
  have hlevn : ENNReal.ofReal (K₀ * Real.exp (l * ((n : ℝ) + 1)) *
      Real.exp (-c' * (Aa * Real.sqrt ((n : ℝ) + 1)) ^ 2)) ≤ ENNReal.ofReal ε₀ :=
    ENNReal.ofReal_le_ofReal (hlev n)
  -- the sharp base at `n+1`
  let t₁ : ℝ≥0 := (n : ℝ≥0) + 1
  have ht₁ : (t₁ : ℝ) = (n : ℝ) + 1 := by simp [t₁]
  have hYv : IsBandVersion P W K.1 ((2 : ℝ) ^ (-((n : ℝ) + 1))) 1 (H t₁) := by
    have h := hH t₁
    change IsBandVersion P W K.1 ((2 : ℝ) ^ (-(t₁ : ℝ))) 1 (H t₁) at h
    rwa [ht₁] at h
  -- the pinned convolution at `t`
  have hXc : ∀ ω, Continuous fun z => mollify p.ρ (dyadicScale t) (hf ω) z :=
    fun ω => continuous_mollify _ _ _
  have hXm : ∀ z, Measurable fun ω => mollify p.ρ (dyadicScale t) (hf ω) z :=
    fun z => (HigherDimLQGMetric.measurable_distOn_apply _).comp hh.1.measurable
  have hbad1 : P {ω | ∃ z ∈ cbox c R, T <
      |mollify p.ρ (dyadicScale t) (hf ω) z - H t₁ z ω|} ≤ ENNReal.ofReal ε₀ := by
    refine le_trans (measure_mono ?_) ((hpin n t hn1 hn2.le _ hs).trans hlevn)
    rintro ω ⟨z, hz, hzs⟩
    exact ⟨z, hbox z hz, by rw [hthr] at hzs; exact hzs⟩
  have h1 := i03_transfer_to_base hd3 K hξ c hr hrR hr0 hr1 hW n hYv hXc hXm hT hbad1
  -- the sharp field at `t`
  have hbad2 : P {ω | ∃ z ∈ cbox c R, T < |H t z ω - H t₁ z ω|} ≤ ENNReal.ofReal ε₀ := by
    refine le_trans (measure_mono ?_) ((hsharp n t (by linarith) (by
      rw [abs_le]; constructor <;> linarith) _ hs).trans hlevn)
    rintro ω ⟨z, hz, hzs⟩
    exact ⟨z, hbox z hz, by rw [hthr] at hzs; exact hzs⟩
  have h2 := i03_transfer_to_base hd3 K hξ c hr hrR hr0 hr1 hW n hYv
    (fun ω => (hH t).continuous ω) (fun z => (hH t).measurable z) hT hbad2
  -- identify both sides
  have hpinq : (Assembly.crossingQuantile p (i03Scale t) A q).toReal =
      LQGMetric.lowerQuantile (P.map fun ω => acrossDist p.ξ.1
        (fun z => mollify p.ρ (dyadicScale t) (hf ω) z) c R r) (ENNReal.ofReal q.toReal) := by
    rw [ENNReal.ofReal_toReal hqtop]
    exact i03_crossingQuantile_eq_coupled p P hh (i03Scale t) A hq0 hq1
  have hshq : i03SharpQuantile P p.ξ.1 H A q t =
      LQGMetric.lowerQuantile (P.map fun ω => acrossDist p.ξ.1 (fun z => H t z ω) c R r)
        (ENNReal.ofReal q.toReal) := by
    rw [ENNReal.ofReal_toReal hqtop]
    rfl
  rw [hpinq, hshq]
  have htri := abs_sub_le
    (Real.log (LQGMetric.lowerQuantile (P.map fun ω => acrossDist p.ξ.1
      (fun z => mollify p.ρ (dyadicScale t) (hf ω) z) c R r) (ENNReal.ofReal q.toReal)))
    (Real.log (LQGMetric.lowerQuantile (P.map fun ω => acrossDist p.ξ.1
      (fun z => H t₁ z ω) c R r) (ENNReal.ofReal q.toReal)))
    (Real.log (LQGMetric.lowerQuantile (P.map fun ω => acrossDist p.ξ.1
      (fun z => H t z ω) c R r) (ENNReal.ofReal q.toReal)))
  rw [abs_sub_comm (Real.log (LQGMetric.lowerQuantile (P.map fun ω => acrossDist p.ξ.1
      (fun z => H t₁ z ω) c R r) (ENNReal.ofReal q.toReal)))] at htri
  have hroot : Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt ((t : ℝ) + 1) :=
    Real.sqrt_le_sqrt (by linarith)
  have hσ : Real.sqrt (((n : ℝ) + 1) * Real.log 2) =
      Real.sqrt (Real.log 2) * Real.sqrt ((n : ℝ) + 1) := by
    rw [Real.sqrt_mul (by positivity), mul_comm]
  rw [hσ] at h1 h2
  refine htri.trans ((add_le_add h1 h2).trans ?_)
  have hK : 0 ≤ p.ξ.1 * (B + 5 * Aa) + p.ξ.1 * Real.sqrt (Real.log 2) * i03LevelConst q.toReal := by
    positivity
  have := mul_le_mul_of_nonneg_left hroot hK
  have hTe : p.ξ.1 * T = p.ξ.1 * (B + 5 * Aa) * Real.sqrt ((n : ℝ) + 1) := by dsimp [T]; ring
  nlinarith

/-- **I03 conditional only on Proposition 6.2.** With IF-02's field comparison,
SV-04.12 (`Qp = Q`) and the pinned annular comparison are proved. -/
theorem i03_holds_of_prop62 (p : Parameters) (hQ : 0 < Q p)
    (pointExponent : S06AnnularPointExponentInput p) :
    AnnularExponentStatement p :=
  i03_holds_of_section_inputs p hQ pointExponent (i03_pointIdent_holds p) (i03_pinning_holds p)

end PositiveQMetric.Interfaces



#print axioms PositiveQMetric.Interfaces.i03_pointIdent_holds
#print axioms PositiveQMetric.Interfaces.i03_crossing_eq
#print axioms PositiveQMetric.Interfaces.i03_ennQuantile_ofReal
#print axioms PositiveQMetric.Interfaces.i03_transfer_to_base
#print axioms PositiveQMetric.Interfaces.i03_crossingQuantile_eq_coupled
#print axioms PositiveQMetric.Interfaces.i03_pinning_holds
#print axioms PositiveQMetric.Interfaces.i03_holds_of_prop62
