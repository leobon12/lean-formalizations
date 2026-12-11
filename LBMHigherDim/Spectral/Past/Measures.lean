import LBMHigherDim.Spectral.Past.Step

/-!
# The two measures of Lemma L3.8 on `ℝ × C(ℝ≥0, ℝ^d)` (blueprint L3, Lemma L3.8)

For a weight `w ≥ 0` and a horizon `n`:
* `pastOccMeasure ν x n w`: `S ↦ E_x ∫_{(0,n]} 1_S(t, ω) w(B_t) dF_t` (on `Λ`);
* `pastHeatMeasure ν x n w`: `S ↦ ∫_{(0,n]} ∫ P_{x,y,t}(S_t) w(y) p_t(x,y) ν(dy) dt`, through the kernel
  `bridgeStartKernel x : (t, y) ↦ δ_t ⊗ P_{x,y,t}`.
They agree on predictable rectangles `(a, b] × Γ`, `Γ ∈ 𝓕⁰_a` (`pastOccMeasure_rect`, from Step 1) and on the whole space.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ} {ν : Measure (Euc d)}

theorem measurable_pastOccKernel [IsLocallyFiniteMeasure ν] (n : ℕ) :
    Measurable fun ω : BrownianPath d => (PCAF.clockKernel ν n ω).map fun t => (t, ω) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have hT : MeasurableSet {p : BrownianPath d × ℝ | (p.2, p.1) ∈ S} := (measurable_snd.prodMk measurable_fst) hS
  have hm : ∀ ω : BrownianPath d, Measurable fun t : ℝ => (t, ω) := fun ω => measurable_id.prodMk measurable_const
  have e : ∀ ω : BrownianPath d, ((PCAF.clockKernel ν n ω).map fun t => (t, ω)) S =
      PCAF.clockKernel ν n ω (Prod.mk ω ⁻¹' {p : BrownianPath d × ℝ | (p.2, p.1) ∈ S}) :=
    fun ω => by rw [Measure.map_apply (hm ω) hS]; rfl
  simp_rw [e]
  exact Kernel.measurable_kernel_prodMk_left_of_finite hT fun ω => PCAF.isFiniteMeasure_clockKernelFun n ω

/-- `S ↦ E_x ∫_{(0,n]} 1_S(t, ω) w(B_t) dF_t` (on `Λ`). -/
noncomputable def pastOccMeasure (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] (x : Euc d) (n : ℕ)
    (w : Euc d → ℝ≥0∞) : Measure (ℝ × BrownianPath d) :=
  ((bm x).bind fun ω => (PCAF.clockKernel ν n ω).map fun t => (t, ω)).withDensity fun p => w (p.2 p.1.toNNReal)

theorem measurable_pastEval' : Measurable fun p : ℝ × BrownianPath d => p.2 p.1.toNNReal :=
  measurable_pastEval.comp measurable_swap

theorem lintegral_pastOccMeasure [IsLocallyFiniteMeasure ν] (x : Euc d) (n : ℕ) {w : Euc d → ℝ≥0∞}
    (hw : Measurable w) {h : ℝ × BrownianPath d → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ p, h p ∂pastOccMeasure ν x n w =
      ∫⁻ ω, ∫⁻ t, w (ω t.toNNReal) * h (t, ω) ∂PCAF.clockKernel ν n ω ∂(bm x) := by
  unfold pastOccMeasure
  have hwm : Measurable fun p : ℝ × BrownianPath d => w (p.2 p.1.toNNReal) := hw.comp measurable_pastEval'
  rw [lintegral_withDensity_eq_lintegral_mul _ hwm hh,
    Measure.lintegral_bind (measurable_pastOccKernel n).aemeasurable (hwm.mul hh).aemeasurable]
  exact lintegral_congr fun ω => lintegral_map (hwm.mul hh) (measurable_id.prodMk measurable_const)

/-- The bridge kernel `(t, y) ↦ P_{x,y,t}`. -/
noncomputable def bridgeKernel (x : Euc d) : Kernel (ℝ × Euc d) (BrownianPath d) :=
  ⟨fun p => bridge x p.2 p.1.toNNReal,
    Measurable.comp (g := fun p : Euc d × Euc d × ℝ≥0 => bridge p.1 p.2.1 p.2.2)
      (f := fun p : ℝ × Euc d => (x, p.2, p.1.toNNReal)) measurable_bridge
      (measurable_const.prodMk (measurable_snd.prodMk (measurable_real_toNNReal.comp measurable_fst)))⟩

instance (x : Euc d) : IsMarkovKernel (bridgeKernel x) :=
  ⟨fun p => by change IsProbabilityMeasure (bridge x p.2 p.1.toNNReal); infer_instance⟩

/-- The kernel `(t, y) ↦ δ_t ⊗ P_{x,y,t}`. -/
noncomputable def bridgeStartKernel (x : Euc d) : Kernel (ℝ × Euc d) (ℝ × BrownianPath d) :=
  Kernel.deterministic Prod.fst measurable_fst ×ₖ bridgeKernel x

theorem lintegral_bridgeStartKernel (x : Euc d) (p : ℝ × Euc d) {h : ℝ × BrownianPath d → ℝ≥0∞}
    (hh : Measurable h) : ∫⁻ q, h q ∂bridgeStartKernel x p = ∫⁻ ω, h (p.1, ω) ∂(bridge x p.2 p.1.toNNReal) := by
  unfold bridgeStartKernel
  rw [Kernel.prod_apply, Kernel.deterministic_apply, lintegral_prod _ hh.aemeasurable,
    lintegral_dirac' _ hh.lintegral_prod_right']
  rfl

/-- `S ↦ ∫_{(0,n]} ∫ P_{x,y,t}(S_t) w(y) p_t(x,y) ν(dy) dt`. -/
noncomputable def pastHeatMeasure (ν : Measure (Euc d)) (x : Euc d) (n : ℕ) (w : Euc d → ℝ≥0∞) :
    Measure (ℝ × BrownianPath d) :=
  ((PCAF.heatMeasure ν x n).withDensity fun p => w p.2).bind (bridgeStartKernel x)

theorem lintegral_pastHeatMeasure [SFinite ν] (x : Euc d) (n : ℕ) {w : Euc d → ℝ≥0∞} (hw : Measurable w)
    {h : ℝ × BrownianPath d → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ p, h p ∂pastHeatMeasure ν x n w =
      ∫⁻ t in Ioc (0 : ℝ) n, ∫⁻ y, (∫⁻ ω, h (t, ω) ∂(bridge x y t.toNNReal)) * w y *
        ENNReal.ofReal (heat t x y) ∂ν := by
  unfold pastHeatMeasure
  have hk : Measurable fun p : ℝ × Euc d => ∫⁻ q, h q ∂bridgeStartKernel x p := hh.lintegral_kernel
  have hw2 : Measurable fun p : ℝ × Euc d => w p.2 := hw.comp measurable_snd
  rw [Measure.lintegral_bind (bridgeStartKernel x).measurable.aemeasurable hh.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hw2 hk, PCAF.lintegral_heatMeasure x n (hw2.mul hk)]
  refine setLIntegral_congr_fun measurableSet_Ioc fun t _ => lintegral_congr fun y => ?_
  simp only [Pi.mul_apply]
  rw [lintegral_bridgeStartKernel x _ hh]
  ring

/-! ### Agreement on predictable rectangles and on the whole space -/

theorem lintegral_clockKernel_eq_indicator [IsLocallyFiniteMeasure ν] (n : ℕ) {ω : BrownianPath d}
    (hω : ClockExists ν ω) (h : ℝ → ℝ≥0∞) :
    ∫⁻ t, h t ∂PCAF.clockKernel ν n ω = ∫⁻ t, (Ioc (0 : ℝ) n).indicator h t ∂clockMeasure (pcafClock ν ω) := by
  rw [PCAF.lintegral_clockKernel n hω, lintegral_indicator measurableSet_Ioc]

/-- `∫_{(0,n]} c(t) Φ(t) dt = ∫_0^∞ 1_{(0,n]}(t) c(t) Φ(t) dt`. -/
theorem setLIntegral_Ioc_eq_Ioi_indicator (n : ℕ) (c Φ : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioc (0 : ℝ) n, c t * Φ t = ∫⁻ t in Ioi (0 : ℝ), (Ioc (0 : ℝ) n).indicator c t * Φ t := by
  have hsupp : Function.support (fun t => (Ioc (0 : ℝ) n).indicator c t * Φ t) ⊆ Ioi 0 := by
    intro t ht
    by_contra h
    exact ht (by simp only; rw [indicator_of_notMem (fun h' => h h'.1), zero_mul])
  rw [setLIntegral_eq_of_support_subset hsupp, ← lintegral_indicator measurableSet_Ioc]
  exact lintegral_congr fun t => indicator_mul_left _ _ _

/-- **`pastOccMeasure = pastHeatMeasure` on rectangles `(a, b] × Γ`, `Γ ∈ 𝓕⁰_a`** (Lemma L3.8, Step 1). -/
theorem pastOccMeasure_rect [IsLocallyFiniteMeasure ν] (hd : 2 ≤ d) (hν : IsKatoPB ν) (x : Euc d) (n : ℕ)
    {w : Euc d → ℝ≥0∞} (hw : Measurable w) (a : ℝ≥0) (b : ℝ) {Γ : Set (BrownianPath d)}
    (hΓ : MeasurableSet[pathSigma d a] Γ) :
    pastOccMeasure ν x n w (Ioc (a : ℝ) b ×ˢ Γ) = pastHeatMeasure ν x n w (Ioc (a : ℝ) b ×ˢ Γ) := by
  have hΛ := PCAF.ae_clockExists hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hν x
  have hΓm : MeasurableSet Γ := pathSigma_le d a _ hΓ
  have hS : MeasurableSet (Ioc (a : ℝ) b ×ˢ Γ) := measurableSet_Ioc.prod hΓm
  set η : ℝ → ℝ≥0∞ := (Ioc (0 : ℝ) n).indicator ((Ioc (a : ℝ) b).indicator 1) with hηdef
  have hη : Measurable η := (measurable_one.indicator measurableSet_Ioc).indicator measurableSet_Ioc
  have hηa : ∀ s ≤ (a : ℝ), η s = 0 := fun s hs => by
    by_cases h1 : s ∈ Ioc (0 : ℝ) n
    · rw [hηdef, indicator_of_mem h1, indicator_of_notMem (fun h => not_lt.mpr hs h.1)]
    · rw [hηdef, indicator_of_notMem h1]
  have hL : pastOccMeasure ν x n w (Ioc (a : ℝ) b ×ˢ Γ) =
      ∫⁻ ω, Γ.indicator 1 ω * ∫⁻ s, η s * w (ω s.toNNReal) ∂clockMeasure (pcafClock ν ω) ∂(bm x) := by
    rw [← lintegral_indicator_one hS, lintegral_pastOccMeasure x n hw (measurable_one.indicator hS)]
    refine lintegral_congr_ae ?_
    filter_upwards [hΛ] with ω h
    rw [lintegral_clockKernel_eq_indicator n h, ← lintegral_const_mul' _ _ (indicator_one_ne_top Γ ω)]
    refine lintegral_congr fun s => ?_
    rw [hηdef]
    by_cases h1 : s ∈ Ioc (0 : ℝ) n <;> by_cases h2 : s ∈ Ioc (a : ℝ) b <;> by_cases h3 : ω ∈ Γ <;>
      simp [h1, h2, h3, indicator_prod_one]
  have hR : pastHeatMeasure ν x n w (Ioc (a : ℝ) b ×ˢ Γ) =
      ∫⁻ s in Ioi (0 : ℝ), η s * ∫⁻ y, bridge x y s.toNNReal Γ * w y * ENNReal.ofReal (heat s x y) ∂ν := by
    rw [← lintegral_indicator_one hS, lintegral_pastHeatMeasure x n hw (measurable_one.indicator hS)]
    have e : ∀ t y, (∫⁻ ω, (Ioc (a : ℝ) b ×ˢ Γ).indicator 1 (t, ω) ∂(bridge x y t.toNNReal)) * w y *
        ENNReal.ofReal (heat t x y) = (Ioc (a : ℝ) b).indicator 1 t *
          (bridge x y t.toNNReal Γ * w y * ENNReal.ofReal (heat t x y)) := by
      intro t y
      simp_rw [indicator_prod_one]
      rw [lintegral_const_mul' _ _ (by by_cases h : t ∈ Ioc (a : ℝ) b <;> simp [h]),
        lintegral_indicator_one hΓm]
      ring
    simp_rw [e]
    rw [show (∫⁻ t in Ioc (0 : ℝ) n, ∫⁻ y, (Ioc (a : ℝ) b).indicator 1 t *
        (bridge x y t.toNNReal Γ * w y * ENNReal.ofReal (heat t x y)) ∂ν) =
        ∫⁻ t in Ioc (0 : ℝ) n, (Ioc (a : ℝ) b).indicator 1 t *
          ∫⁻ y, bridge x y t.toNNReal Γ * w y * ENNReal.ofReal (heat t x y) ∂ν from
      lintegral_congr fun t => lintegral_const_mul' _ _ (by by_cases h : t ∈ Ioc (a : ℝ) b <;> simp [h])]
    exact setLIntegral_Ioc_eq_Ioi_indicator n _ _
  rw [hL, hR, lintegral_indicator_mul_clock_past hd hν x hΓ hη hηa hw]

theorem pastOccMeasure_univ_eq [IsLocallyFiniteMeasure ν] (x : Euc d) (n : ℕ) {w : Euc d → ℝ≥0∞}
    (hw : Measurable w) :
    pastOccMeasure ν x n w univ = pastOccMeasure ν x n w (Ioc ((0 : ℝ≥0) : ℝ) n ×ˢ univ) := by
  have hS : MeasurableSet (Ioc ((0 : ℝ≥0) : ℝ) n ×ˢ (univ : Set (BrownianPath d))) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  rw [← lintegral_indicator_one hS, ← setLIntegral_one, setLIntegral_univ,
    lintegral_pastOccMeasure x n hw measurable_const, lintegral_pastOccMeasure x n hw (measurable_one.indicator hS)]
  refine lintegral_congr fun ω => ?_
  rw [PCAF.clockKernel_apply]
  unfold PCAF.clockKernelFun
  split_ifs
  · refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    show w (ω t.toNNReal) * 1 = w (ω t.toNNReal) * (Ioc ((0 : ℝ≥0) : ℝ) n ×ˢ univ).indicator 1 (t, ω)
    rw [indicator_of_mem (show (t, ω) ∈ Ioc ((0 : ℝ≥0) : ℝ) n ×ˢ (univ : Set (BrownianPath d)) from
      ⟨by simpa using ht, mem_univ _⟩)]
    simp
  · simp

theorem pastHeatMeasure_univ_eq [SFinite ν] (x : Euc d) (n : ℕ) {w : Euc d → ℝ≥0∞} (hw : Measurable w) :
    pastHeatMeasure ν x n w univ = pastHeatMeasure ν x n w (Ioc ((0 : ℝ≥0) : ℝ) n ×ˢ univ) := by
  have hS : MeasurableSet (Ioc ((0 : ℝ≥0) : ℝ) n ×ˢ (univ : Set (BrownianPath d))) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  rw [← lintegral_indicator_one hS, ← setLIntegral_one, setLIntegral_univ,
    lintegral_pastHeatMeasure x n hw measurable_const, lintegral_pastHeatMeasure x n hw (measurable_one.indicator hS)]
  refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => lintegral_congr fun y => ?_
  congr 2
  refine lintegral_congr fun ω => ?_
  rw [indicator_of_mem (show (t, ω) ∈ Ioc ((0 : ℝ≥0) : ℝ) n ×ˢ (univ : Set (BrownianPath d)) from
    ⟨by simpa using ht, mem_univ _⟩)]
  rfl

/-- `pastHeatMeasure` is finite for a bounded weight with bounded support. -/
theorem pastHeatMeasure_univ_lt_top [IsLocallyFiniteMeasure ν] (hd : 2 ≤ d) (hν : IsKatoPB ν) (x : Euc d) (n : ℕ)
    {w : Euc d → ℝ≥0∞} (hw : Measurable w) {R : ℝ} (hR : 0 < R) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hwle : ∀ y, w y ≤ (Metric.ball (0 : Euc d) R).indicator (fun _ => M) y) :
    pastHeatMeasure ν x n w univ < ⊤ := by
  have hB : MeasurableSet (Ioc (0 : ℝ) n ×ˢ Metric.ball (0 : Euc d) R) := measurableSet_Ioc.prod measurableSet_ball
  have hI : Measurable fun p : ℝ × Euc d => M * (Ioc (0 : ℝ) n ×ˢ Metric.ball (0 : Euc d) R).indicator 1 p :=
    measurable_const.mul (measurable_one.indicator hB)
  calc pastHeatMeasure ν x n w univ
      = ∫⁻ t in Ioc (0 : ℝ) n, ∫⁻ y, (∫⁻ _ω, (1 : ℝ≥0∞) ∂(bridge x y t.toNNReal)) * w y *
          ENNReal.ofReal (heat t x y) ∂ν := by
        rw [← setLIntegral_one, setLIntegral_univ, lintegral_pastHeatMeasure x n hw measurable_const]
    _ ≤ ∫⁻ t in Ioc (0 : ℝ) n, ∫⁻ y, M * (Ioc (0 : ℝ) n ×ˢ Metric.ball (0 : Euc d) R).indicator 1 (t, y) *
          ENNReal.ofReal (heat t x y) ∂ν := by
        refine setLIntegral_mono' measurableSet_Ioc fun t ht => lintegral_mono fun y => ?_
        rw [lintegral_const, measure_univ, mul_one, one_mul]
        refine mul_le_mul' ((hwle y).trans ?_) le_rfl
        by_cases hy : y ∈ Metric.ball (0 : Euc d) R
        · rw [indicator_of_mem hy, indicator_of_mem (show (t, y) ∈ Ioc (0 : ℝ) n ×ˢ Metric.ball (0 : Euc d) R from
            ⟨ht, hy⟩)]; simp
        · rw [indicator_of_notMem hy]; exact bot_le
    _ = M * PCAF.heatMeasure ν x n (Ioc (0 : ℝ) n ×ˢ Metric.ball (0 : Euc d) R) := by
        rw [← PCAF.lintegral_heatMeasure x n hI, lintegral_const_mul _ (measurable_one.indicator hB),
          lintegral_indicator_one hB]
    _ < ⊤ := ENNReal.mul_lt_top hM.lt_top (PCAF.heatMeasure_rect_ne_top hd hν x n 0 n R hR).lt_top

/-- **The two measures agree on the predictable σ-algebra** (π–λ over the predictable rectangles). -/
theorem trim_pastOccMeasure_eq [IsLocallyFiniteMeasure ν] (hd : 2 ≤ d) (hν : IsKatoPB ν) (x : Euc d) (n : ℕ)
    {w : Euc d → ℝ≥0∞} (hw : Measurable w) {R : ℝ} (hR : 0 < R) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hwle : ∀ y, w y ≤ (Metric.ball (0 : Euc d) R).indicator (fun _ => M) y) :
    (pastOccMeasure ν x n w).trim predSigma_le = (pastHeatMeasure ν x n w).trim predSigma_le := by
  have : IsFiniteMeasure ((pastHeatMeasure ν x n w).trim predSigma_le) :=
    ⟨by rw [trim_measurableSet_eq predSigma_le (@MeasurableSet.univ _ (predSigma d))]
        exact pastHeatMeasure_univ_lt_top hd hν x n hw hR hM hwle⟩
  refine (ext_of_generate_finite (predRects d) rfl isPiSystem_predRects ?_ ?_).symm
  · rintro S ⟨a, b, Γ, ha, hΓ, rfl⟩
    rw [trim_measurableSet_eq _ (measurableSet_predSigma_rect ha b hΓ),
      trim_measurableSet_eq _ (measurableSet_predSigma_rect ha b hΓ)]
    exact (pastOccMeasure_rect hd hν x n hw a b hΓ).symm
  · rw [trim_measurableSet_eq _ (@MeasurableSet.univ _ (predSigma d)),
      trim_measurableSet_eq _ (@MeasurableSet.univ _ (predSigma d)), pastOccMeasure_univ_eq x n hw,
      pastHeatMeasure_univ_eq x n hw]
    exact (pastOccMeasure_rect hd hν x n hw 0 n (@MeasurableSet.univ _ (pathSigma d 0))).symm

/-- Integrals of predictable functions against the two measures agree. -/
theorem lintegral_pastOccMeasure_eq_of_pred [IsLocallyFiniteMeasure ν] (hd : 2 ≤ d) (hν : IsKatoPB ν) (x : Euc d)
    (n : ℕ) {w : Euc d → ℝ≥0∞} (hw : Measurable w) {R : ℝ} (hR : 0 < R) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hwle : ∀ y, w y ≤ (Metric.ball (0 : Euc d) R).indicator (fun _ => M) y)
    {Ψ : ℝ × BrownianPath d → ℝ≥0∞} (hΨ : Measurable[predSigma d] Ψ) :
    ∫⁻ p, Ψ p ∂pastOccMeasure ν x n w = ∫⁻ p, Ψ p ∂pastHeatMeasure ν x n w := by
  rw [← lintegral_trim predSigma_le hΨ, ← lintegral_trim predSigma_le hΨ,
    trim_pastOccMeasure_eq hd hν x n hw hR hM hwle]

end LBMHigherDim
