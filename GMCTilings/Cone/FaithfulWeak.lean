import GMCTilings.Cone.Faithful

/-!
# Faithfulness in the weak form (2C.b): Lemma T2C.5 as stated

If the laws of `(S_{s+σ_y} - S_{σ_y})_{s ≥ T}` converge weakly on `C([T, ∞))` as `y → ∞`, the limit is the restriction of `P^rec`.

Beyond (2.c) and the Cesàro mean, this needs total variation for bounded functions: `lintegral_ofReal_le_of_measure_le`, by the layer-cake formula.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace GMCTilings
namespace Cone

theorem locallyCompactSpace_Ici (T : ℝ) : LocallyCompactSpace (Ici T) :=
  isClosed_Ici.isClosedEmbedding_subtypeVal.locallyCompactSpace

theorem sigmaCompactSpace_Ici (T : ℝ) : SigmaCompactSpace (Ici T) :=
  isClosed_Ici.isClosedEmbedding_subtypeVal.sigmaCompactSpace

attribute [local instance] locallyCompactSpace_Ici sigmaCompactSpace_Ici

/-- The restriction `ρ_T : C(ℝ) → C([T, ∞))`. -/
def restrictPath (T : ℝ) (S : C(ℝ, ℝ)) : C(Ici T, ℝ) := S.restrict (Ici T)

theorem measurable_restrictPath (T : ℝ) : Measurable (restrictPath T) :=
  (ContinuousMap.continuous_restrict (Ici T)).measurable

/-- Total variation for bounded functions, by the layer-cake formula. -/
theorem lintegral_ofReal_le_of_measure_le {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω} {f : Ω → ℝ} (hf : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) {C δ : ℝ} (h1 : ∀ x, f x ≤ C)
    (hle : ∀ B, MeasurableSet B → μ B ≤ ν B + ENNReal.ofReal δ) (hδ : 0 ≤ δ) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂ν + ENNReal.ofReal (C * δ) := by
  rw [lintegral_eq_lintegral_meas_lt μ (ae_of_all _ h0) hf.aemeasurable,
    lintegral_eq_lintegral_meas_lt ν (ae_of_all _ h0) hf.aemeasurable]
  have hpt : ∀ t ∈ Ioi (0 : ℝ), μ {a | t < f a} ≤ ν {a | t < f a} + (Iio C).indicator (fun _ => ENNReal.ofReal δ) t := by
    intro t _
    by_cases ht : t < C
    · rw [indicator_of_mem (mem_Iio.2 ht)]
      exact hle _ (measurableSet_lt measurable_const hf)
    · rw [indicator_of_notMem (by simpa using ht), add_zero]
      have hempty : {a | t < f a} = ∅ := by
        ext a
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        exact (h1 a).trans (not_lt.1 ht)
      simp [hempty]
  calc ∫⁻ t in Ioi 0, μ {a | t < f a}
      ≤ ∫⁻ t in Ioi 0, (ν {a | t < f a} + (Iio C).indicator (fun _ => ENNReal.ofReal δ) t) :=
        setLIntegral_mono' measurableSet_Ioi hpt
    _ = (∫⁻ t in Ioi 0, ν {a | t < f a}) + ∫⁻ t in Ioi 0, (Iio C).indicator (fun _ => ENNReal.ofReal δ) t :=
        lintegral_add_right _ (measurable_const.indicator measurableSet_Iio)
    _ = _ := by
        congr 1
        rw [lintegral_indicator_const measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
          show Iio C ∩ Ioi (0 : ℝ) = Ioo 0 C by ext; simp [and_comm], Real.volume_Ioo, sub_zero,
          ← ENNReal.ofReal_mul hδ, mul_comm]

namespace RecordLaw

variable {P : Measure C(ℝ, ℝ)} {κ : ℝ}

theorem isProbabilityMeasure_levelAvg (hP : RecordLaw P κ) {N : ℝ} (hN : 0 < N) (a : ℝ) :
    IsProbabilityMeasure (levelAvg P κ a N) := by
  have := hP.prob
  refine ⟨?_⟩
  have hprob := hP.isProbabilityMeasure_levelLaw
  rw [levelAvg, Measure.smul_apply, smul_eq_mul,
    Measure.bind_apply MeasurableSet.univ (measurable_levelLaw hP.pos hP.sublinear).aemeasurable]
  simp only [measure_univ, lintegral_const, MeasurableSet.univ, Measure.restrict_apply, univ_inter, Real.volume_Ioc, one_mul]
  rw [show a + N - a = N by ring]
  exact ENNReal.inv_mul_cancel (by simpa using hN) ENNReal.ofReal_ne_top

/-- The level-average of a bounded function converges to its `P^rec` integral. -/
theorem tendsto_lintegral_levelAvg (hP : RecordLaw P κ) {cS : ℝ} (hc : ∀ T : ℝ, 0 ≤ T → ∫ S, |S T| ∂P ≤ √T + cS)
    {G : C(ℝ, ℝ) → ℝ} (hG : Measurable G) (h0 : ∀ S, 0 ≤ G S) {C : ℝ} (hC : 0 ≤ C) (h1 : ∀ S, G S ≤ C) :
    Tendsto (fun N : ℝ => (∫⁻ S, ENNReal.ofReal (G S) ∂levelAvg P κ 0 N).toReal) atTop
      (𝓝 (∫⁻ S, ENNReal.ofReal (G S) ∂palmLaw P κ).toReal) := by
  have := hP.prob
  have hprob := hP.isProbabilityMeasure_palmLaw
  have hκ := hP.pos
  set c₀ := 2 * ∫ S, drawdown κ S 0 ∂P + cS with hc₀
  have hfin : ∀ ν : Measure C(ℝ, ℝ), IsProbabilityMeasure ν → ∫⁻ S, ENNReal.ofReal (G S) ∂ν ≠ ⊤ := fun ν _ => by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal C) ENNReal.ofReal_ne_top ?_
    calc ∫⁻ S, ENNReal.ofReal (G S) ∂ν ≤ ∫⁻ _, ENNReal.ofReal C ∂ν := lintegral_mono fun S => ENNReal.ofReal_le_ofReal (h1 S)
      _ = _ := by simp
  have hb : Tendsto (fun N : ℝ => C * ((|(0 : ℝ)| + c₀ + √(N / κ)) / N)) atTop (𝓝 (C * 0)) :=
    (tendsto_levelBound (|(0 : ℝ)| + c₀) hκ).const_mul C
  rw [mul_zero] at hb
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hb
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
  have hprobA := hP.isProbabilityMeasure_levelAvg hN 0
  have hδ : 0 ≤ (|(0 : ℝ)| + c₀ + √(N / κ)) / N := by
    have hc0 : 0 ≤ c₀ := by
      have h1' : 0 ≤ cS := by
        have h := hc 0 le_rfl
        have h' : 0 ≤ ∫ S, |S 0| ∂P := integral_nonneg fun _ => abs_nonneg _
        simpa using h'.trans h
      have hD : 0 ≤ ∫ S, drawdown κ S 0 ∂P := integral_nonneg_of_ae (by
        filter_upwards [hP.sublinear] with S hS using drawdown_nonneg hκ hS 0)
      rw [hc₀]
      positivity
    positivity
  set δ := (|(0 : ℝ)| + c₀ + √(N / κ)) / N with hδdef
  have hbound : ∀ B, MeasurableSet B → |(levelAvg P κ 0 N).real B - (palmLaw P κ).real B| ≤ δ := fun B hB =>
    hP.abs_levelAvg_sub_palmLaw_le hc 0 hN hB
  have hle1 : ∀ B, MeasurableSet B → levelAvg P κ 0 N B ≤ palmLaw P κ B + ENNReal.ofReal δ := fun B hB => by
    have h := (abs_le.1 (hbound B hB)).2
    rw [← ofReal_measureReal (μ := levelAvg P κ 0 N) (s := B), ← ofReal_measureReal (μ := palmLaw P κ) (s := B),
      ← ENNReal.ofReal_add measureReal_nonneg hδ]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hle2 : ∀ B, MeasurableSet B → palmLaw P κ B ≤ levelAvg P κ 0 N B + ENNReal.ofReal δ := fun B hB => by
    have h := (abs_le.1 (hbound B hB)).1
    rw [← ofReal_measureReal (μ := levelAvg P κ 0 N) (s := B), ← ofReal_measureReal (μ := palmLaw P κ) (s := B),
      ← ENNReal.ofReal_add measureReal_nonneg hδ]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h3 := lintegral_ofReal_le_of_measure_le hG h0 h1 hle1 hδ
  have h4 := lintegral_ofReal_le_of_measure_le hG h0 h1 hle2 hδ
  rw [Real.dist_eq]
  exact toReal_abs_sub_le (by positivity) (hfin _ hprobA) (hfin _ hprob) h3 h4

/-- The level-average of a bounded function is the Cesàro mean of its integrals against `Q_y`. -/
theorem toReal_lintegral_levelAvg (hP : RecordLaw P κ) {G : C(ℝ, ℝ) → ℝ} (hG : Measurable G) (h0 : ∀ S, 0 ≤ G S) {C : ℝ}
    (h1 : ∀ S, G S ≤ C) {N : ℝ} (hN : 0 < N) :
    (∫⁻ S, ENNReal.ofReal (G S) ∂levelAvg P κ 0 N).toReal = N⁻¹ * ∫ y in Ioc 0 N, ∫ S, G S ∂levelLaw P κ y := by
  have := hP.prob
  have hprobL := hP.isProbabilityMeasure_levelLaw
  have hκ := hP.pos
  have hmL := measurable_levelLaw hκ hP.sublinear
  have hmf : Measurable fun S => ENNReal.ofReal (G S) := hG.ennreal_ofReal
  have hmI : Measurable fun y => ∫⁻ S, ENNReal.ofReal (G S) ∂levelLaw P κ y := (Measure.measurable_lintegral hmf).comp hmL
  have hfin : ∀ y, ∫⁻ S, ENNReal.ofReal (G S) ∂levelLaw P κ y < ⊤ := fun y => by
    refine lt_of_le_of_lt (b := ENNReal.ofReal C) ?_ ENNReal.ofReal_lt_top
    calc ∫⁻ S, ENNReal.ofReal (G S) ∂levelLaw P κ y ≤ ∫⁻ _, ENNReal.ofReal C ∂levelLaw P κ y :=
          lintegral_mono fun S => ENNReal.ofReal_le_ofReal (h1 S)
      _ = _ := by simp
  have hinner : ∀ y, ∫ S, G S ∂levelLaw P κ y = (∫⁻ S, ENNReal.ofReal (G S) ∂levelLaw P κ y).toReal := fun y =>
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hG.aestronglyMeasurable
  simp_rw [hinner]
  rw [integral_toReal hmI.aemeasurable (Eventually.of_forall hfin), levelAvg, lintegral_smul_measure,
    Measure.lintegral_bind hmL.aemeasurable hmf.aemeasurable, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hN.le, zero_add]

/-- **Lemma T2C.5**: a weak first-passage limit on `C([T, ∞))` is the restriction of `P^rec`. -/
theorem eq_map_restrict_palmLaw (hP : RecordLaw P κ) {cS : ℝ} (hc : ∀ T : ℝ, 0 ≤ T → ∫ S, |S T| ∂P ≤ √T + cS) {T : ℝ}
    {μ : Measure C(Ici T, ℝ)} [IsProbabilityMeasure μ]
    (hlim : ∀ F : C(Ici T, ℝ) →ᵇ ℝ, Tendsto (fun y => ∫ S, F (restrictPath T S) ∂levelLaw P κ y) atTop (𝓝 (∫ x, F x ∂μ))) :
    μ = (palmLaw P κ).map (restrictPath T) := by
  have := hP.prob
  have hprob := hP.isProbabilityMeasure_palmLaw
  have hprobL := hP.isProbabilityMeasure_levelLaw
  have hmρ := measurable_restrictPath T
  refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun f => ?_
  have hmf : Measurable fun x => (f x : ℝ≥0∞) := f.continuous.measurable.coe_nnreal_ennreal
  rw [lintegral_map hmf hmρ]
  let F : C(Ici T, ℝ) →ᵇ ℝ := ⟨⟨fun x => (f x : ℝ), NNReal.continuous_coe.comp f.continuous⟩, f.map_bounded'⟩
  set C := ‖F‖ with hCdef
  have hC : 0 ≤ C := norm_nonneg _
  let G : C(ℝ, ℝ) → ℝ := fun S => F (restrictPath T S)
  have hG : Measurable G := F.continuous.measurable.comp hmρ
  have h0 : ∀ S, 0 ≤ G S := fun S => (f _).2
  have h1 : ∀ S, G S ≤ C := fun S => (le_abs_self _).trans (F.norm_coe_le_norm _)
  have hgm : Measurable fun y => ∫ S, G S ∂levelLaw P κ y := by
    have hmfG : Measurable fun S => ENNReal.ofReal (G S) := hG.ennreal_ofReal
    have hI : Measurable fun y => ∫⁻ S, ENNReal.ofReal (G S) ∂levelLaw P κ y :=
      (Measure.measurable_lintegral hmfG).comp (measurable_levelLaw hP.pos hP.sublinear)
    have heq : (fun y => ∫ S, G S ∂levelLaw P κ y) = fun y => (∫⁻ S, ENNReal.ofReal (G S) ∂levelLaw P κ y).toReal :=
      funext fun y => integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hG.aestronglyMeasurable
    rw [heq]
    exact hI.ennreal_toReal
  have hgb : ∀ y, |∫ S, G S ∂levelLaw P κ y| ≤ C := fun y => by
    rw [abs_of_nonneg (integral_nonneg h0)]
    have hint : Integrable G (levelLaw P κ y) := by
      refine Integrable.of_bound hG.aestronglyMeasurable C (ae_of_all _ fun S => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 S)]
      exact h1 S
    calc ∫ S, G S ∂levelLaw P κ y ≤ ∫ _, C ∂levelLaw P κ y := integral_mono hint (integrable_const _) h1
      _ = C := by simp
  have hces := tendsto_cesaro_of_tendsto hgm hgb (hlim F)
  have hlim2 := hP.tendsto_lintegral_levelAvg hc hG h0 hC h1
  have hces2 : Tendsto (fun N : ℝ => (∫⁻ S, ENNReal.ofReal (G S) ∂levelAvg P κ 0 N).toReal) atTop (𝓝 (∫ x, F x ∂μ)) := by
    refine hces.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    exact (hP.toReal_lintegral_levelAvg hG h0 h1 hN).symm
  have heq := tendsto_nhds_unique hces2 hlim2
  have hμ : ∫⁻ x, (f x : ℝ≥0∞) ∂μ = ENNReal.ofReal (∫ x, F x ∂μ) := by
    have h2 := integral_eq_lintegral_of_nonneg_ae (μ := μ) (f := fun x => F x) (ae_of_all _ fun x => (f x).2)
      F.continuous.aestronglyMeasurable
    have hof : ∫⁻ x, ENNReal.ofReal (F x) ∂μ = ∫⁻ x, (f x : ℝ≥0∞) ∂μ :=
      lintegral_congr fun x => ENNReal.ofReal_coe_nnreal
    rw [h2, hof, ENNReal.ofReal_toReal (BoundedContinuousFunction.lintegral_lt_top_of_nnreal μ f).ne]
  have hpalm : ∫⁻ S, ((f (restrictPath T S) : ℝ≥0) : ℝ≥0∞) ∂palmLaw P κ = ∫⁻ S, ENNReal.ofReal (G S) ∂palmLaw P κ :=
    lintegral_congr fun S => ENNReal.ofReal_coe_nnreal.symm
  have hfinP : ∫⁻ S, ENNReal.ofReal (G S) ∂palmLaw P κ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal C) ENNReal.ofReal_ne_top ?_
    calc ∫⁻ S, ENNReal.ofReal (G S) ∂palmLaw P κ ≤ ∫⁻ _, ENNReal.ofReal C ∂palmLaw P κ :=
          lintegral_mono fun S => ENNReal.ofReal_le_ofReal (h1 S)
      _ = _ := by simp
  rw [hμ, hpalm, heq, ENNReal.ofReal_toReal hfinP]

end RecordLaw

end Cone
end GMCTilings
