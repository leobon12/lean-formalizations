import LBMHigherDim.PCAF.Revuz2.Dyadic

/-!
# Path-valued occupation measures of the clock (blueprint L2, Lemma L2.12)

* `pathOccMeasure ν x n`: `S ↦ E_x ∫_{(0,n]} 1_S(t, θ_t ω) dF^ν_t` (on `Λ`), a measure on `ℝ × C(ℝ≥0, ℝ^d)`;
* `pathHeatMeasure ν x n`: `S ↦ ∫_{(0,n]} ∫ p_t(x,y) P_y(S_t) ν(dy) dt`;
* `startKernel d : (t, y) ↦ δ_t ⊗ P_y`;
* facts on the clock measure on `Λ`: no atoms, increments, and agreement with `clockKernel` for integrands vanishing late.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim.PCAF

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ} {ν : Measure (Euc d)}

/-! ### The shift -/

theorem measurable_shiftPath_uncurry :
    Measurable fun p : BrownianPath d × ℝ => shiftPath p.2.toNNReal p.1 := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  have heval : Measurable (fun p : BrownianPath d × ℝ≥0 => p.1 p.2) := by fun_prop
  exact heval.comp (measurable_fst.prodMk ((measurable_real_toNNReal.comp measurable_snd).add_const u))

theorem measurable_shiftPath_nnreal (t : ℝ≥0) : Measurable fun ω : BrownianPath d => shiftPath t ω := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  exact measurable_eval_path (t + u)

/-- `s ↦ θ_s ω` is continuous (compact-open topology). -/
theorem continuous_shiftPath_left (ω : BrownianPath d) : Continuous fun s : ℝ≥0 => shiftPath s ω := by
  have h1 : Continuous fun s : ℝ≥0 => (ContinuousMap.curry ⟨fun p : ℝ≥0 × ℝ≥0 => p.1 + p.2, by fun_prop⟩ s) :=
    (ContinuousMap.curry _).continuous
  exact (ContinuousMap.continuous_postcomp ω).comp h1

theorem shiftPath_apply' (s t : ℝ≥0) (ω : BrownianPath d) : shiftPath s ω t = ω (s + t) := rfl

theorem shiftPath_apply_zero (s : ℝ≥0) (ω : BrownianPath d) : shiftPath s ω 0 = ω s := by
  rw [shiftPath_apply', add_zero]

/-! ### The clock measure on `Λ` -/

/-- On `Λ`, `dF` has no atoms. -/
theorem clockMeasure_singleton [IsLocallyFiniteMeasure ν] {ω : BrownianPath d} (hω : ClockExists ν ω) (a : ℝ) :
    clockMeasure (pcafClock ν ω) {a} = 0 := by
  have hm := monotone_pcafClock (ν := ν) ω
  have hfin := ClockExists.pcafClock_ne_top hω
  have hc := continuous_pathReal (ClockExists.continuous_pcafClock hω) hfin
  have hf : ⇑(monotone_pathReal hm hfin).stieltjesFunction = pathReal (pcafClock ν ω) :=
    funext (stieltjesFunction_apply_of_continuous _ hc)
  rw [clockMeasure_eq hm hfin, StieltjesFunction.measure_singleton, hf,
    leftLim_eq_of_tendsto ((hc.tendsto a).mono_left nhdsWithin_le_nhds), sub_self,
    ENNReal.ofReal_zero]

/-- On `Λ`, `dF((s,t]) = F_t − F_s` for `0 ≤ s ≤ t`. -/
theorem clockMeasure_Ioc_eq_sub [IsLocallyFiniteMeasure ν] {ω : BrownianPath d} (hω : ClockExists ν ω) {s t : ℝ}
    (hst : s ≤ t) :
    clockMeasure (pcafClock ν ω) (Ioc s t) = pcafClock ν ω t.toNNReal - pcafClock ν ω s.toNNReal := by
  have hm := monotone_pcafClock (ν := ν) ω
  have hfin := ClockExists.pcafClock_ne_top hω
  rw [clockMeasure_Ioc hm (ClockExists.continuous_pcafClock hω) hfin]
  unfold pathReal
  rw [← ENNReal.toReal_sub_of_le (hm (Real.toNNReal_mono hst)) (hfin _),
    ENNReal.ofReal_toReal (ENNReal.sub_ne_top (hfin _))]

/-- On `Λ`, `dF((-∞,t]) = F_t`. -/
theorem clockMeasure_Iic_eq [IsLocallyFiniteMeasure ν] {ω : BrownianPath d} (hω : ClockExists ν ω) (t : ℝ) :
    clockMeasure (pcafClock ν ω) (Iic t) = pcafClock ν ω t.toNNReal := by
  rcases le_or_gt t 0 with ht | ht
  · rw [measure_mono_null (Iic_subset_Iic.mpr ht) (clockMeasure_Iic_zero hω), Real.toNNReal_of_nonpos ht,
      pcafClock_zero]
  · rw [← Iic_union_Ioc_eq_Iic ht.le, measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
      clockMeasure_Iic_zero hω, zero_add, clockMeasure_Ioc_eq_sub hω ht.le, Real.toNNReal_zero, pcafClock_zero,
      tsub_zero]

/-- On `Λ`, integrals against `dF` of integrands vanishing after `N` are integrals against `clockKernel ν N`. -/
theorem lintegral_clockKernel_eq [IsLocallyFiniteMeasure ν] (N : ℕ) {ω : BrownianPath d} (hω : ClockExists ν ω)
    {h : ℝ → ℝ≥0∞} (hh : ∀ t, (N : ℝ) < t → h t = 0) :
    ∫⁻ t, h t ∂clockKernel ν N ω = ∫⁻ t, h t ∂clockMeasure (pcafClock ν ω) := by
  rw [lintegral_clockKernel N hω, ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr_ae ?_
  have h0 : ∀ᵐ t ∂clockMeasure (pcafClock ν ω), t ∈ Ioi (0 : ℝ) := by
    rw [ae_iff]
    have e : {a : ℝ | ¬a ∈ Ioi (0 : ℝ)} = Iic 0 := by ext a; simp
    rw [e]; exact clockMeasure_Iic_zero hω
  filter_upwards [h0] with t ht
  by_cases htN : t ≤ N
  · rw [Set.indicator_of_mem (show t ∈ Ioc (0 : ℝ) N from ⟨ht, htN⟩)]
  · rw [Set.indicator_of_notMem (fun h => htN h.2), hh t (not_le.mp htN)]

/-! ### The two measures on `ℝ × C(ℝ≥0, ℝ^d)` -/

theorem measurable_pathOccMap (ω : BrownianPath d) : Measurable fun t : ℝ => (t, shiftPath t.toNNReal ω) :=
  measurable_id.prodMk (measurable_shiftPath_uncurry.comp (measurable_const.prodMk measurable_id))

theorem measurable_pathOccKernel [IsLocallyFiniteMeasure ν] (n : ℕ) :
    Measurable fun ω : BrownianPath d => (clockKernel ν n ω).map fun t => (t, shiftPath t.toNNReal ω) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have hT : MeasurableSet {p : BrownianPath d × ℝ | (p.2, shiftPath p.2.toNNReal p.1) ∈ S} :=
    (measurable_snd.prodMk measurable_shiftPath_uncurry) hS
  have e : ∀ ω : BrownianPath d, ((clockKernel ν n ω).map fun t => (t, shiftPath t.toNNReal ω)) S =
      clockKernel ν n ω (Prod.mk ω ⁻¹' {p : BrownianPath d × ℝ | (p.2, shiftPath p.2.toNNReal p.1) ∈ S}) :=
    fun ω => by rw [Measure.map_apply (measurable_pathOccMap ω) hS]; rfl
  simp_rw [e]
  exact Kernel.measurable_kernel_prodMk_left_of_finite hT fun ω => isFiniteMeasure_clockKernelFun n ω

/-- `S ↦ E_x ∫_{(0,n]} 1_S(t, θ_t ω) dF_t` (on `Λ`). -/
noncomputable def pathOccMeasure (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] (x : Euc d) (n : ℕ) :
    Measure (ℝ × BrownianPath d) :=
  (bm x).bind fun ω => (clockKernel ν n ω).map fun t => (t, shiftPath t.toNNReal ω)

theorem lintegral_pathOccMeasure [IsLocallyFiniteMeasure ν] (x : Euc d) (n : ℕ) {h : ℝ × BrownianPath d → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ p, h p ∂pathOccMeasure ν x n = ∫⁻ ω, ∫⁻ t, h (t, shiftPath t.toNNReal ω) ∂clockKernel ν n ω ∂(bm x) := by
  unfold pathOccMeasure
  rw [Measure.lintegral_bind (measurable_pathOccKernel n).aemeasurable hh.aemeasurable]
  exact lintegral_congr fun ω => lintegral_map hh (measurable_pathOccMap ω)

/-- The kernel `(t, y) ↦ δ_t ⊗ P_y`. -/
noncomputable def startKernel (d : ℕ) : Kernel (ℝ × Euc d) (ℝ × BrownianPath d) :=
  Kernel.deterministic Prod.fst measurable_fst ×ₖ (bmKernel d).comap Prod.snd measurable_snd

theorem lintegral_startKernel (p : ℝ × Euc d) {h : ℝ × BrownianPath d → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ q, h q ∂startKernel d p = ∫⁻ ω, h (p.1, ω) ∂(bm p.2) := by
  unfold startKernel
  rw [Kernel.prod_apply, Kernel.deterministic_apply, Kernel.comap_apply, bmKernel_apply,
    lintegral_prod _ hh.aemeasurable, lintegral_dirac' _ hh.lintegral_prod_right']

/-- `S ↦ ∫_{(0,n]} ∫ p_t(x,y) P_y(S_t) ν(dy) dt`. -/
noncomputable def pathHeatMeasure (ν : Measure (Euc d)) (x : Euc d) (n : ℕ) : Measure (ℝ × BrownianPath d) :=
  (heatMeasure ν x n).bind (startKernel d)

theorem lintegral_pathHeatMeasure [SFinite ν] (x : Euc d) (n : ℕ) {h : ℝ × BrownianPath d → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ p, h p ∂pathHeatMeasure ν x n =
      ∫⁻ t in Ioc (0 : ℝ) n, ∫⁻ y, (∫⁻ ω, h (t, ω) ∂(bm y)) * ENNReal.ofReal (heat t x y) ∂ν := by
  unfold pathHeatMeasure
  rw [Measure.lintegral_bind (startKernel d).measurable.aemeasurable hh.aemeasurable]
  have hm : Measurable fun p : ℝ × Euc d => ∫⁻ q, h q ∂startKernel d p := hh.lintegral_kernel
  rw [lintegral_heatMeasure x n hm]
  simp_rw [lintegral_startKernel _ hh]

/-- The total mass of `pathOccMeasure` is at most `E_x F_n`. -/
theorem pathOccMeasure_univ_le [IsLocallyFiniteMeasure ν] (x : Euc d) (n : ℕ) :
    pathOccMeasure ν x n univ ≤ ∫⁻ ω, pcafClock ν ω n ∂(bm x) := by
  rw [← setLIntegral_one, setLIntegral_univ, lintegral_pathOccMeasure x n measurable_const]
  refine lintegral_mono fun ω => ?_
  rw [lintegral_one, clockKernel_apply, clockKernelFun_univ]
  by_cases hω : ω ∈ {ω | ClockExists ν ω}
  · rw [Set.indicator_of_mem hω]
    unfold pathReal
    rw [Real.toNNReal_zero, pcafClock_zero, ENNReal.toReal_zero, sub_zero, Real.toNNReal_natCast]
    exact ENNReal.ofReal_toReal_le
  · rw [Set.indicator_of_notMem hω]; exact bot_le

end LBMHigherDim.PCAF
