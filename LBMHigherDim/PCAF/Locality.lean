import LBMHigherDim.PCAF.RevuzExt

/-!
# Locality of the clock (blueprint L2, Theorem L2.10(f))

`clockMeasure_withDensity_locality`: if `ν = ν'` on an open set `U` and `U₁ = {y : dist(y, Uᶜ) > 1}`, then on `Λ(ν) ∩ Λ(ν')`
the Lebesgue–Stieltjes measures satisfy `1_{U₁}(B_u) dF^ν_u = 1_{U₁}(B_u) dF^{ν'}_u` on `ℝ` (times `≥ 0`; no mass below `0`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim.PCAF

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ}

/-- `U₁ = {y : dist(y, Uᶜ) > 1}`. -/
def innerSet (U : Set (Euc d)) : Set (Euc d) := {y | 1 < infDist y Uᶜ}

theorem isOpen_innerSet (U : Set (Euc d)) : IsOpen (innerSet U) :=
  isOpen_lt continuous_const (continuous_infDist_pt _)

theorem ball_subset_of_mem_innerSet {U : Set (Euc d)} {y : Euc d} (hy : y ∈ innerSet U) {ε : ℝ} (hε : ε ≤ 1) :
    ball y ε ⊆ U := by
  intro w hw
  by_contra hwU
  have h1 : infDist y Uᶜ ≤ dist y w := infDist_le_dist_of_mem hwU
  rw [mem_ball, dist_comm] at hw
  have : (1 : ℝ) < infDist y Uᶜ := hy
  linarith

theorem mollDens_eq_of_restrict_eq {ν ν' : Measure (Euc d)} {U : Set (Euc d)} (hU : IsOpen U)
    (h : ν.restrict U = ν'.restrict U) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {y : Euc d} (hy : y ∈ innerSet U) :
    mollDens ν ε y = mollDens ν' ε y := by
  rw [← mollDens_restrict hε ν hU.measurableSet (ball_subset_of_mem_innerSet hy hε1),
    ← mollDens_restrict hε ν' hU.measurableSet (ball_subset_of_mem_innerSet hy hε1), h]

/-- Locality for continuous test functions supported in `U₁`. -/
theorem lintegral_clockMeasure_locality {ν ν' : Measure (Euc d)} [IsLocallyFiniteMeasure ν]
    [IsLocallyFiniteMeasure ν'] {U : Set (Euc d)} (hU : IsOpen U) (h : ν.restrict U = ν'.restrict U)
    {ω : BrownianPath d} (hω : ClockExists ν ω) (hω' : ClockExists ν' ω) {lo hi : ℝ} (hlh : lo < hi)
    {g : Euc d → ℝ} (hg : Continuous g) (hg0 : ∀ y, 0 ≤ g y) (hgs : ∀ y, y ∉ innerSet U → g y = 0) :
    ∫⁻ t, ENNReal.ofReal ((Ioc lo hi).indicator (fun t => g (ω t.toNNReal)) t) ∂clockMeasure (pcafClock ν ω) =
      ∫⁻ t, ENNReal.ofReal ((Ioc lo hi).indicator (fun t => g (ω t.toNNReal)) t) ∂clockMeasure (pcafClock ν' ω) := by
  have hc : Continuous fun t : ℝ => g (ω t.toNNReal) := hg.comp (ω.continuous.comp continuous_real_toNNReal)
  have h1 := tendsto_lintegral_clockMeasure hω hc (fun t => hg0 _) hlh
  have h2 := tendsto_lintegral_clockMeasure hω' hc (fun t => hg0 _) hlh
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hhm : Measurable fun t => ENNReal.ofReal ((Ioc lo hi).indicator (fun t => g (ω t.toNNReal)) t) :=
    (hc.measurable.indicator measurableSet_Ioc).ennreal_ofReal
  rw [lintegral_clockMeasure_clockApprox (dyadic_pos k) ω hhm, lintegral_clockMeasure_clockApprox (dyadic_pos k) ω hhm]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  by_cases hgt : ω t.toNNReal ∈ innerSet U
  · have hk1 : ((1 : ℝ) / 2) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [mollDens_eq_of_restrict_eq hU h (dyadic_pos k) hk1 hgt]
  · have : (Ioc lo hi).indicator (fun t => g (ω t.toNNReal)) t = 0 := by
      by_cases ht : t ∈ Ioc lo hi
      · rw [Set.indicator_of_mem ht, hgs _ hgt]
      · exact Set.indicator_of_notMem ht _
    simp [this]

/-- **Theorem L2.10(f), locality**: if `ν = ν'` on the open set `U`, then on `Λ(ν) ∩ Λ(ν')`,
`1_{U₁}(B_u) dF^ν_u = 1_{U₁}(B_u) dF^{ν'}_u` as measures (`U₁ = {dist(·, Uᶜ) > 1}`). -/
theorem clockMeasure_withDensity_locality {ν ν' : Measure (Euc d)} [IsLocallyFiniteMeasure ν]
    [IsLocallyFiniteMeasure ν'] {U : Set (Euc d)} (hU : IsOpen U) (h : ν.restrict U = ν'.restrict U)
    {ω : BrownianPath d} (hω : ClockExists ν ω) (hω' : ClockExists ν' ω) :
    (clockMeasure (pcafClock ν ω)).withDensity (fun u => (innerSet U).indicator 1 (ω u.toNNReal)) =
      (clockMeasure (pcafClock ν' ω)).withDensity (fun u => (innerSet U).indicator 1 (ω u.toNNReal)) := by
  have hev : Measurable fun u : ℝ => ω u.toNNReal := (ω.continuous.comp continuous_real_toNNReal).measurable
  have hdm : Measurable fun u : ℝ => (innerSet U).indicator (1 : Euc d → ℝ≥0∞) (ω u.toNNReal) :=
    (measurable_one.indicator (isOpen_innerSet U).measurableSet).comp hev
  refine Measure.ext_of_Ioc' _ _ (fun a b hab => ?_) (fun a b hab => ?_)
  · rw [withDensity_apply _ measurableSet_Ioc]
    refine ne_top_of_le_ne_top ?_ ((setLIntegral_mono measurable_const fun u _ => ?_).trans_eq
      (setLIntegral_const (Ioc a b) (1 : ℝ≥0∞)))
    · rw [one_mul, clockMeasure_Ioc (monotone_pcafClock ω) (ClockExists.continuous_pcafClock hω)
        (ClockExists.pcafClock_ne_top hω)]
      exact ENNReal.ofReal_ne_top
    · by_cases hu : ω u.toNNReal ∈ innerSet U <;> simp [hu]
  · rw [withDensity_apply _ measurableSet_Ioc, withDensity_apply _ measurableSet_Ioc]
    by_cases hUu : innerSet U = univ
    · have hall : U = univ := by
        refine eq_univ_of_forall fun y => ?_
        exact ball_subset_of_mem_innerSet (hUu ▸ mem_univ y) le_rfl (mem_ball_self one_pos)
      have hνν : ν = ν' := by rw [hall, Measure.restrict_univ, Measure.restrict_univ] at h; exact h
      subst hνν; rfl
    -- approximate `1_{U₁}` by continuous functions
    have hlim : ∀ (μ : Measure (Euc d)) [IsLocallyFiniteMeasure μ], ClockExists μ ω →
        ∫⁻ u in Ioc a b, (innerSet U).indicator 1 (ω u.toNNReal) ∂clockMeasure (pcafClock μ ω) =
          ⨆ j : ℕ, ∫⁻ t, ENNReal.ofReal ((Ioc a b).indicator (fun t => gApprox (innerSet U) j (ω t.toNNReal)) t)
            ∂clockMeasure (pcafClock μ ω) := by
      intro μ _ _
      rw [← lintegral_iSup]
      · rw [← lintegral_indicator measurableSet_Ioc]
        refine lintegral_congr fun t => ?_
        by_cases ht : t ∈ Ioc a b
        · rw [Set.indicator_of_mem ht]
          simp_rw [Set.indicator_of_mem ht]
          exact (tendsto_ofReal_gApprox (isOpen_innerSet U) hUu _).symm
        · rw [Set.indicator_of_notMem ht]
          simp_rw [Set.indicator_of_notMem ht]
          simp
      · intro j
        exact (((continuous_gApprox _ j).comp (ω.continuous.comp continuous_real_toNNReal)).measurable.indicator
          measurableSet_Ioc).ennreal_ofReal
      · intro i j hij t
        exact ENNReal.ofReal_le_ofReal (Set.indicator_le_indicator (monotone_gApprox _ _ hij))
    rw [hlim ν hω, hlim ν' hω']
    congr 1; funext j
    exact lintegral_clockMeasure_locality hU h hω hω' hab (continuous_gApprox _ j) (gApprox_nonneg _ j)
      fun y hy => by
        unfold gApprox
        rw [infDist_zero_of_mem (show y ∈ (innerSet U)ᶜ from hy), mul_zero, min_eq_right zero_le_one, zero_mul]

end LBMHigherDim.PCAF
