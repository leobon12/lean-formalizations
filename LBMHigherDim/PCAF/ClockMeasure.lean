import LBMHigherDim.PCAF.Stieltjes
import LBMHigherDim.PCAF.Covariance

/-!
# The Stieltjes measures of the mollified clocks and of the limsup clock (blueprint L2, Theorem L2.10(d),(f))

* `clockMeasure_clockApprox`: `dA^ε_t = (ν * ρ_ε)(B_t) dt` on `(0,∞)` (every path);
* `tendsto_lintegral_clockMeasure`: on `Λ`, `∫ h dA^{2^{-k}} → ∫ h dF^ν` for continuous `h ≥ 0` with bounded support;
* `lintegral_clockMeasure_locality` (Theorem L2.10(f), the form used in Lemma L2.12): if `g ∈ C_c(B(0,r))` and `ν = ν'` on
  `B(0,r+1)`, then `∫ η(t) g(B_t) dF^ν_t = ∫ η(t) g(B_t) dF^{ν'}_t` on `Λ ∩ Λ'`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim.PCAF

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ} {ν : Measure (Euc d)}

theorem pathReal_clockApprox [IsLocallyFiniteMeasure ν] {ε : ℝ} (hε : 0 < ε) (ω : BrownianPath d) (t : ℝ) :
    pathReal (fun u => ENNReal.ofReal (clockApprox ν ε ω u)) t = clockApprox ν ε ω t.toNNReal :=
  ENNReal.toReal_ofReal (clockApprox_nonneg ν hε _ _)

theorem monotone_ofReal_clockApprox [IsLocallyFiniteMeasure ν] {ε : ℝ} (hε : 0 < ε) (ω : BrownianPath d) :
    Monotone fun u => ENNReal.ofReal (clockApprox ν ε ω u) := fun _ _ h =>
  ENNReal.ofReal_le_ofReal (monotone_clockApprox ν hε ω h)

theorem continuous_ofReal_clockApprox [IsLocallyFiniteMeasure ν] {ε : ℝ} (hε : 0 < ε) (ω : BrownianPath d) :
    Continuous fun u => ENNReal.ofReal (clockApprox ν ε ω u) :=
  ENNReal.continuous_ofReal.comp (continuous_clockApprox ν hε ω)

/-- **`dA^ε_t = (ν * ρ_ε)(B_t) dt` on `(0, ∞)`** for every path. -/
theorem clockMeasure_clockApprox [IsLocallyFiniteMeasure ν] {ε : ℝ} (hε : 0 < ε) (ω : BrownianPath d) :
    clockMeasure (fun u => ENNReal.ofReal (clockApprox ν ε ω u)) =
      (volume.restrict (Ioi (0 : ℝ))).withDensity fun s => ENNReal.ofReal (mollDens ν ε (ω s.toNNReal)) := by
  have hm := monotone_ofReal_clockApprox (ν := ν) hε ω
  have hfin : ∀ u, ENNReal.ofReal (clockApprox ν ε ω u) ≠ ⊤ := fun _ => ENNReal.ofReal_ne_top
  rw [clockMeasure_eq hm hfin]
  refine Measure.ext_of_Ioc _ _ fun a b hab => ?_
  rw [measure_Ioc_of_continuous _ (continuous_pathReal (continuous_ofReal_clockApprox hε ω) hfin),
    pathReal_clockApprox hε, pathReal_clockApprox hε, withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc]
  have hab' : a.toNNReal ≤ b.toNNReal := Real.toNNReal_mono hab.le
  have hset : Ioc a b ∩ Ioi 0 = Ioc (a.toNNReal : ℝ) (b.toNNReal : ℝ) := by
    ext s; simp only [mem_inter_iff, mem_Ioc, mem_Ioi, Real.coe_toNNReal']
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨max_lt h1 h3, le_max_of_le_left h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨(le_max_left a 0).trans_lt h1, ?_⟩, (le_max_right a 0).trans_lt h1⟩
      rcases le_total b 0 with hb | hb
      · rw [max_eq_right hb] at h2; linarith [(le_max_right a 0).trans_lt h1]
      · rwa [max_eq_left hb] at h2
  rw [hset, ENNReal.ofReal_sub _ (clockApprox_nonneg ν hε _ _), ofReal_clockApprox ν hε, ofReal_clockApprox ν hε]
  have hsub : Ioc (0 : ℝ) a.toNNReal ⊆ Ioc 0 b.toNNReal := Ioc_subset_Ioc_right (by exact_mod_cast hab')
  have hfin' : ∫⁻ s in Ioc (0 : ℝ) a.toNNReal, ENNReal.ofReal (mollDens ν ε (ω s.toNNReal)) ≠ ⊤ := by
    rw [← ofReal_clockApprox ν hε]; exact ENNReal.ofReal_ne_top
  rw [← Ioc_union_Ioc_eq_Ioc (NNReal.coe_nonneg _) (by exact_mod_cast hab'),
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl), ENNReal.add_sub_cancel_left hfin']

/-- `∫ h dA^ε = ∫_0^∞ h(t) (ν * ρ_ε)(B_t) dt`. -/
theorem lintegral_clockMeasure_clockApprox [IsLocallyFiniteMeasure ν] {ε : ℝ} (hε : 0 < ε) (ω : BrownianPath d)
    {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ t, h t ∂clockMeasure (fun u => ENNReal.ofReal (clockApprox ν ε ω u)) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (mollDens ν ε (ω t.toNNReal)) * h t := by
  rw [clockMeasure_clockApprox hε, lintegral_withDensity_eq_lintegral_mul _ _ hh]
  · rfl
  · exact ((continuous_mollDens ν hε).measurable.comp
      ((ω.continuous.comp continuous_real_toNNReal).measurable)).ennreal_ofReal

/-- **Weak convergence on `Λ`**: `∫ 1_{(lo,hi]} c dA^{2^{-k}} → ∫ 1_{(lo,hi]} c dF^ν` for continuous `c ≥ 0`. -/
theorem tendsto_lintegral_clockMeasure [IsLocallyFiniteMeasure ν] {ω : BrownianPath d} (hω : ClockExists ν ω)
    {c : ℝ → ℝ} (hc : Continuous c) (hc0 : ∀ t, 0 ≤ c t) {lo hi : ℝ} (hlh : lo < hi) :
    Tendsto (fun k : ℕ => ∫⁻ t, ENNReal.ofReal ((Ioc lo hi).indicator c t) ∂clockMeasure (fun u => ENNReal.ofReal
      (clockApprox ν ((1 / 2) ^ k) ω u))) atTop
      (𝓝 (∫⁻ t, ENNReal.ofReal ((Ioc lo hi).indicator c t) ∂clockMeasure (pcafClock ν ω))) := by
  have hF := monotone_pcafClock (ν := ν) ω
  have hFfin := ClockExists.pcafClock_ne_top hω
  have hFc := ClockExists.continuous_pcafClock hω
  obtain ⟨Bc, hBc⟩ : ∃ B : ℝ, ∀ t ∈ Icc lo hi, c t ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := lo) (b := hi)).exists_bound_of_continuousOn hc.continuousOn
    exact ⟨B, fun t ht => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hB t ht)⟩
  have huc : UniformContinuousOn ((Ioc lo hi).indicator c) (Ioc lo hi) := by
    have h1 : UniformContinuousOn c (Ioc lo hi) :=
      ((isCompact_Icc (a := lo) (b := hi)).uniformContinuousOn_of_continuous hc.continuousOn).mono Ioc_subset_Icc_self
    refine h1.congr fun t ht => ?_
    rw [Set.indicator_of_mem ht]
  have hB : ∀ t, (Ioc lo hi).indicator c t ≤ max Bc 0 := fun t => by
    by_cases ht : t ∈ Ioc lo hi
    · rw [Set.indicator_of_mem ht]; exact (hBc t (Ioc_subset_Icc_self ht)).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem ht]; exact le_max_right _ _
  simp_rw [clockMeasure_eq (monotone_ofReal_clockApprox (dyadic_pos _) ω) (fun _ => ENNReal.ofReal_ne_top),
    clockMeasure_eq hF hFfin]
  refine tendsto_lintegral_stieltjes (fun k => monotone_pathReal (monotone_ofReal_clockApprox (dyadic_pos k) ω)
    (fun _ => ENNReal.ofReal_ne_top)) _
    (fun k => continuous_pathReal (continuous_ofReal_clockApprox (dyadic_pos k) ω) fun _ => ENNReal.ofReal_ne_top)
    (continuous_pathReal hFc hFfin) (fun t => ?_) (hc.measurable.indicator measurableSet_Ioc)
    (fun t => Set.indicator_nonneg (fun s _ => hc0 s) t) hlh huc hB (fun t ht => Set.indicator_of_notMem ht _)
  simp_rw [pathReal_clockApprox (dyadic_pos _)]
  have := (ENNReal.tendsto_toReal (hFfin t.toNNReal)).comp (ClockExists.tendsto_pcafClock hω t.toNNReal)
  refine this.congr fun k => ?_
  exact ENNReal.toReal_ofReal (clockApprox_nonneg ν (dyadic_pos k) _ _)

/-- **Locality (Theorem L2.10(f), the form of Lemma L2.12, Step 1)**: for `g` continuous, vanishing off `B(0,r)`, and
`ν' = ν|_{B(0,r+1)}`: on `Λ(ν) ∩ Λ(ν')`, `∫ 1_{(a,b]}(t) g(B_t) dF^ν_t = ∫ 1_{(a,b]}(t) g(B_t) dF^{ν'}_t`. -/
theorem lintegral_clockMeasure_restrict [IsLocallyFiniteMeasure ν] {r : ℝ} {ω : BrownianPath d}
    (hω : ClockExists ν ω) (hω' : ClockExists (ν.restrict (ball (0 : Euc d) (r + 1))) ω)
    {lo hi : ℝ} (hlh : lo < hi) {g : Euc d → ℝ} (hg : Continuous g) (hg0 : ∀ y, 0 ≤ g y)
    (hgs : ∀ y, y ∉ ball (0 : Euc d) r → g y = 0) :
    ∫⁻ t, ENNReal.ofReal ((Ioc lo hi).indicator (fun t => g (ω t.toNNReal)) t) ∂clockMeasure (pcafClock ν ω) =
      ∫⁻ t, ENNReal.ofReal ((Ioc lo hi).indicator (fun t => g (ω t.toNNReal)) t)
        ∂clockMeasure (pcafClock (ν.restrict (ball (0 : Euc d) (r + 1))) ω) := by
  have hc : Continuous fun t : ℝ => g (ω t.toNNReal) := hg.comp (ω.continuous.comp continuous_real_toNNReal)
  have h1 := tendsto_lintegral_clockMeasure hω hc (fun t => hg0 _) hlh
  have h2 := tendsto_lintegral_clockMeasure hω' hc (fun t => hg0 _) hlh
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hhm : Measurable fun t => ENNReal.ofReal ((Ioc lo hi).indicator (fun t => g (ω t.toNNReal)) t) :=
    (hc.measurable.indicator measurableSet_Ioc).ennreal_ofReal
  rw [lintegral_clockMeasure_clockApprox (dyadic_pos k) ω hhm, lintegral_clockMeasure_clockApprox (dyadic_pos k) ω hhm]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  by_cases hgt : ω t.toNNReal ∈ ball (0 : Euc d) r
  · have hk1 : ((1 : ℝ) / 2) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [mollDens_restrict (dyadic_pos k) ν measurableSet_ball]
    intro y hy
    rw [mem_ball, dist_zero_right] at hgt ⊢
    rw [mem_ball, dist_eq_norm] at hy
    calc ‖y‖ ≤ ‖y - ω t.toNNReal‖ + ‖ω t.toNNReal‖ := by
          calc ‖y‖ = ‖(y - ω t.toNNReal) + ω t.toNNReal‖ := by rw [sub_add_cancel]
            _ ≤ _ := norm_add_le _ _
      _ < r + 1 := by linarith
  · have : (Ioc lo hi).indicator (fun t => g (ω t.toNNReal)) t = 0 := by
      by_cases ht : t ∈ Ioc lo hi
      · rw [Set.indicator_of_mem ht, hgs _ hgt]
      · exact Set.indicator_of_notMem ht _
    simp [this]

end LBMHigherDim.PCAF
