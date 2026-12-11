import PositiveQMetric.S04.Similarity

/-!
# SV-04.11 (other ratios, part): annuli `B̄_R(z) \ B_r(z)` with `r < R ≤ 2r`

Proposition 4.4, "other ratios", paper p. 21, source text lines 1096–1103.
For a ratio in `(1,2]` both bounds of the blueprint's argument are available:

* upper: a crossing of the `(r,2r)` annulus first meets `S_R`, so
  `D(S_r, S_R) ≤ D(S_r, S_{2r})` pathwise (`acrossDist_mono_outer`);
* lower (the blueprint's finite shell cover): cover `B̄_r(z)` by finitely many
  cubes `B̄_s(w)`, `s = (R-r)/4`, `w ∈ B̄_r(z)`; every competitor crosses one
  of the `(s,2s)` shells (`min_small_acrossDist_le`). A union bound at level
  `1/(4J)` and the SV-04.10 window place the median above
  `s · q_{1/(4J)}(T_n) e^{-C√(n+1)}`.

Hence every such annulus has the annular exponent `Q_a` of SV-04.9
(`generalAnnulusMedian_annularQ_limit`). Ratios `> 2` additionally need the
compact-set upper bound of SV-04.11 and are not covered by this module.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open HigherDimLFPP HigherDimLFPP.Conc HigherDimLQGMetric HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (cbox obox obox_subset_cbox isOpen_obox)

namespace PositiveQMetric

/-- Lower median of the crossing `D(S_r(z), S_R(z))` by the sharp field. -/
def generalAnnulusMedian {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ξ : ℝ)
    (Y : ℕ → Space d → Ω → ℝ) (z : Space d) (r R : ℝ) (n : ℕ) : ℝ :=
  LQGMetric.lowerQuantile (P.map fun ω => acrossDist ξ (fun x => Y n x ω) z R r)
    (ENNReal.ofReal (1 / 2))

/-- Enlarging the outer radius can only increase the crossing distance. -/
theorem acrossDist_mono_outer {d : ℕ} (hd : 0 < d) {ξ : ℝ} {φ : Space d → ℝ}
    (hφ : Continuous φ) (z : Space d) {r R R' : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hRR' : R ≤ R') :
    acrossDist ξ φ z R r ≤ acrossDist ξ φ z R' r := by
  apply le_lfppSetDist (lsph_nonempty hd z hr) (lsph_nonempty hd z (hr.trans (hrR.le.trans hRR')))
  intro x hx y hy
  refine acrossDist_le_lfppDistOn hφ hrR hx.1 ?_ (pcwJoined_univ x y)
  intro hyo
  exact hy.2 (fun i => lt_of_lt_of_le (hyo i) hRR')

/-- The finite shell cover lower bound. -/
theorem min_small_acrossDist_le {d : ℕ} (hd : 0 < d) {ξ : ℝ} {φ : Space d → ℝ}
    (hφ : Continuous φ) (z : Space d) {r R s : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hs : 0 < s)
    (t : Finset (Space d)) (ht : t.Nonempty) (hcover : cbox z r ⊆ ⋃ w ∈ t, cbox w s)
    (hfar : ∀ w ∈ t, cbox w (2 * s) ⊆ obox z R) :
    t.inf' ht (fun w => acrossDist ξ φ w (2 * s) s) ≤ acrossDist ξ φ z R r := by
  apply le_lfppSetDist (lsph_nonempty hd z hr) (lsph_nonempty hd z (hr.trans hrR.le))
  intro x hx y hy
  obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.mp (hcover hx.1)
  refine (Finset.inf'_le _ hw).trans (acrossDist_le_lfppDistOn hφ (by linarith) hxw ?_
    (pcwJoined_univ x y))
  intro hyo
  exact hy.2 (hfar w hw (obox_subset_cbox w (2 * s) hyo))

/-- The lower `u`-quantile bounds the strict lower tail by `u`. -/
theorem measure_lt_lowerQuantile_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) {u : ℝ≥0∞} (hu0 : 0 < u)
    (hu1 : u < 1) : P {ω | X ω < LQGMetric.lowerQuantile (P.map X) u} ≤ u := by
  have h := LQGMetric.le_measure_Ici_lowerQuantile (μ := P.map X) hu0 hu1
  have he : P {ω | X ω < LQGMetric.lowerQuantile (P.map X) u} =
      (P.map X) (Iio (LQGMetric.lowerQuantile (P.map X) u)) := by
    rw [Measure.map_apply hX measurableSet_Iio]; rfl
  rw [he, LQGMetric.measure_Iio_eq_one_sub]
  calc 1 - (P.map X) (Ici (LQGMetric.lowerQuantile (P.map X) u)) ≤ 1 - (1 - u) :=
        tsub_le_tsub_left h 1
    _ = u := ENNReal.sub_sub_cancel ENNReal.one_ne_top hu1.le

/-- SV-04.11 for every cube annulus of ratio in `(1,2]`: the annular exponent. -/
theorem generalAnnulusMedian_annularQ_limit {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ}
    (hξ : 0 < ξ) (z : Space d) {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hR2 : R ≤ 2 * r)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    {Y : ℕ → Space d → Ω → ℝ} (hY : IsDyadicRealization K.1 P W Y) :
    Tendsto (fun n : ℕ => Real.log (generalAnnulusMedian P ξ Y z r R n) / Real.log 2 / n)
      atTop (𝓝 (-(1 - ξ * annularQ K ξ))) := by
  have hd0 : 0 < d := by omega
  have hW := hY.whiteNoise
  haveI : IsProbabilityMeasure P := hW.isProbabilityMeasure
  -- the finite cover
  let s : ℝ := (R - r) / 4
  have hs : 0 < s := by dsimp [s]; linarith
  obtain ⟨t, htK, hcov⟩ := (isCompact_cbox z r).elim_nhds_subcover (fun w => obox w s)
    (fun w _ => (isOpen_obox w s).mem_nhds (fun i => by simp [hs]))
  have hcover : cbox z r ⊆ ⋃ w ∈ t, cbox w s := fun x hx => by
    obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.mp (hcov hx)
    exact mem_iUnion₂.mpr ⟨w, hw, obox_subset_cbox w s hxw⟩
  have ht : t.Nonempty := by
    obtain ⟨w, hw, -⟩ := mem_iUnion₂.mp (hcov (show z ∈ cbox z r from fun i => by simp [hr.le]))
    exact ⟨w, hw⟩
  have hfar : ∀ w ∈ t, cbox w (2 * s) ⊆ obox z R := by
    intro w hw x hx i
    have h1 := htK w hw i
    have h2 := hx i
    have : |x i - z i| ≤ |x i - w i| + |w i - z i| := by
      have := abs_add_le (x i - w i) (w i - z i); simpa using this
    dsimp [s] at h2
    linarith
  let J : ℕ := t.card
  have hJ : 0 < J := Finset.card_pos.mpr ht
  let u : ℝ := 1 / (4 * J)
  have hu0 : 0 < u := by dsimp [u]; positivity
  have hu1 : u < 1 := by
    dsimp [u]; rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    linarith
  obtain ⟨C, hC, hwin⟩ := annulusQuantile_log_window hd K hξ hs hu0 hu1
  -- lower and upper sequences
  let lowSeq : ℕ → ℝ := fun n =>
    Real.log (crossingQuantile P ξ Y u n) + Real.log s - C * Real.sqrt ((n : ℝ) + 1)
  let upSeq : ℕ → ℝ := fun n => Real.log (annulusQuantile P ξ Y z r (1 / 2) n)
  have hlowLim : Tendsto (fun n : ℕ => lowSeq n / Real.log 2 / n) atTop
      (𝓝 (-(1 - ξ * annularQ K ξ))) := by
    refine normalized_limit_of_sqrt_log_error (a := fun n => Real.log (crossingQuantile P ξ Y u n))
      (C := |Real.log s| + C) (fun n => ?_) (crossingQuantile_annularQ_limit hd K hξ hu0 hu1 hY)
    have hs1 : 1 ≤ Real.sqrt ((n : ℝ) + 1) := by
      simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (n : ℝ) + 1 by
        have := Nat.cast_nonneg (α := ℝ) n; linarith)
    change |Real.log (crossingQuantile P ξ Y u n) + Real.log s - C * Real.sqrt ((n : ℝ) + 1) -
      Real.log (crossingQuantile P ξ Y u n)| ≤ _
    have he : Real.log (crossingQuantile P ξ Y u n) + Real.log s - C * Real.sqrt ((n : ℝ) + 1) -
        Real.log (crossingQuantile P ξ Y u n) = Real.log s - C * Real.sqrt ((n : ℝ) + 1) := by ring
    rw [he]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ C * Real.sqrt ((n : ℝ) + 1))]
    nlinarith [abs_nonneg (Real.log s)]
  have hupLim : Tendsto (fun n : ℕ => upSeq n / Real.log 2 / n) atTop
      (𝓝 (-(1 - ξ * annularQ K ξ))) :=
    annulusQuantile_annularQ_limit hd K hξ hr z (by norm_num) (by norm_num) hY
  -- the bounds, for `n ≥ 1`
  have hbounds : ∀ n : ℕ, 1 ≤ n →
      lowSeq n ≤ Real.log (generalAnnulusMedian P ξ Y z r R n) ∧
      Real.log (generalAnnulusMedian P ξ Y z r R n) ≤ upSeq n := by
    intro n hn
    have hc : ∀ ω, Continuous fun x => Y n x ω := (hY.band n).continuous
    have hmT : Measurable fun ω => acrossDist ξ (fun x => Y n x ω) z R r :=
      measurable_acrossDist (hY.band n).continuous (hY.band n).measurable ξ z R r
    have hmedpos : 0 < generalAnnulusMedian P ξ Y z r R n :=
      lowerQuantile_map_pos hmT.aemeasurable
        (ae_of_all _ fun ω => acrossDist_pos hd0 (hc ω) hr.le hrR)
        (ENNReal.ofReal_pos.mpr (by norm_num)) (ENNReal.ofReal_lt_one.mpr (by norm_num))
    constructor
    · -- lower bound by the cover
      let q : Space d → ℝ := fun w => annulusQuantile P ξ Y w s u n
      obtain ⟨w₀, hw₀, hmin⟩ := Finset.exists_min_image t q ht
      have hsmall : P {ω | acrossDist ξ (fun x => Y n x ω) z R r < q w₀} <
          ENNReal.ofReal (1 / 2) := by
        have hsub : {ω | acrossDist ξ (fun x => Y n x ω) z R r < q w₀} ⊆
            ⋃ w ∈ t, {ω | acrossDist ξ (fun x => Y n x ω) w (2 * s) s < q w} := by
          intro ω hω
          obtain ⟨w₁, hw₁, heq⟩ := Finset.exists_mem_eq_inf' ht
            (fun w => acrossDist ξ (fun x => Y n x ω) w (2 * s) s)
          have hle := min_small_acrossDist_le (ξ := ξ) hd0 (hc ω) z hr.le hrR hs t ht hcover hfar
          rw [heq] at hle
          exact mem_iUnion₂.mpr ⟨w₁, hw₁, lt_of_le_of_lt hle (lt_of_lt_of_le hω (hmin w₁ hw₁))⟩
        have heach : ∀ w ∈ t, P {ω | acrossDist ξ (fun x => Y n x ω) w (2 * s) s < q w} ≤
            ENNReal.ofReal u := fun w _ =>
          measure_lt_lowerQuantile_le
            (measurable_acrossDist (hY.band n).continuous (hY.band n).measurable ξ w _ _)
            (ENNReal.ofReal_pos.mpr hu0) (ENNReal.ofReal_lt_one.mpr hu1)
        calc P {ω | acrossDist ξ (fun x => Y n x ω) z R r < q w₀}
            ≤ ∑ w ∈ t, P {ω | acrossDist ξ (fun x => Y n x ω) w (2 * s) s < q w} :=
              (measure_mono hsub).trans (measure_biUnion_finset_le t _)
          _ ≤ ∑ _w ∈ t, ENNReal.ofReal u := Finset.sum_le_sum heach
          _ = ENNReal.ofReal (J * u) := by
              rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
                ENNReal.ofReal_natCast]
          _ < ENNReal.ofReal (1 / 2) := by
              rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
              dsimp [u]
              have : (J : ℝ) * (1 / (4 * J)) = 1 / 4 := by field_simp
              rw [this]; norm_num
      have hmed : q w₀ ≤ generalAnnulusMedian P ξ Y z r R n :=
        le_lowerQuantile_of_measure_lt hmT.aemeasurable (ENNReal.ofReal_pos.mpr (by norm_num))
          (ENNReal.ofReal_lt_one.mpr (by norm_num)) hsmall
      have hwin₀ := hwin w₀ hY n hn
      have hqpos : 0 < q w₀ := by
        have hmX := measurable_acrossDist (hY.band n).continuous (hY.band n).measurable ξ w₀
          (2 * s) s
        exact lowerQuantile_map_pos hmX.aemeasurable
          (ae_of_all _ fun ω => acrossDist_pos hd0 (hc ω) hs.le (by linarith))
          (ENNReal.ofReal_pos.mpr hu0) (ENNReal.ofReal_lt_one.mpr hu1)
      have hl := Real.log_le_log hqpos hmed
      have := (abs_le.mp hwin₀).1
      change Real.log (crossingQuantile P ξ Y u n) + Real.log s - C * Real.sqrt ((n : ℝ) + 1) ≤ _
      change -(C * Real.sqrt ((n : ℝ) + 1)) ≤ Real.log (q w₀) - Real.log s -
        Real.log (crossingQuantile P ξ Y u n) at this
      linarith
    · -- upper bound by truncation
      have hle : ∀ ω, acrossDist ξ (fun x => Y n x ω) z R r ≤
          acrossDist ξ (fun x => Y n x ω) z (2 * r) r := fun ω =>
        acrossDist_mono_outer hd0 (hc ω) z hr.le hrR hR2
      have hmT2 : Measurable fun ω => acrossDist ξ (fun x => Y n x ω) z (2 * r) r :=
        measurable_acrossDist (hY.band n).continuous (hY.band n).measurable ξ z _ _
      set x := annulusQuantile P ξ Y z r (1 / 2) n
      have hhalf : ENNReal.ofReal (1 / 2) ≤
          (P.map fun ω => acrossDist ξ (fun x => Y n x ω) z (2 * r) r) (Iic x) :=
        (LQGMetric.le_measure_Iic_iff_lowerQuantile_le (ENNReal.ofReal_pos.mpr (by norm_num))
          (ENNReal.ofReal_lt_one.mpr (by norm_num))).2 le_rfl
      rw [Measure.map_apply hmT2 measurableSet_Iic] at hhalf
      have hq : generalAnnulusMedian P ξ Y z r R n ≤ x :=
        HigherDimLFPP.L33.lowerQuantile_le_of_le_on hmT (ENNReal.ofReal_pos.mpr (by norm_num))
          (ENNReal.ofReal_lt_one.mpr (by norm_num))
          (G := (fun ω => acrossDist ξ (fun x => Y n x ω) z (2 * r) r) ⁻¹' Iic x)
          (fun ω hω => (hle ω).trans hω) hhalf
      exact Real.log_le_log hmedpos hq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlowLim hupLim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    exact div_le_div_of_nonneg_right (hbounds n hn).1 (Real.log_pos one_lt_two).le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    exact div_le_div_of_nonneg_right (hbounds n hn).2 (Real.log_pos one_lt_two).le

end PositiveQMetric

#print axioms PositiveQMetric.generalAnnulusMedian_annularQ_limit
