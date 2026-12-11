import LBMHigherDim.PCAF.Locality

/-!
# Locality of the clock with margin `0` (blueprint L2, Theorem L2.10(f); used for L2A.4)

LBM-PCAF's `clockMeasure_withDensity_locality` compares `dF^ν` and `dF^{ν'}` on `{B_u ∈ U₁}`, `U₁ = {dist(·, Uᶜ) > 1}` (the
mollifier scales are `≤ 1`). Since the dyadic scales tend to `0`, the same holds on `{B_u ∈ U_δ}` for every `δ > 0`, hence
on `{B_u ∈ U}`: `clockMeasure_withDensity_locality_open`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim.Spectral

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ}

/-- Locality for continuous test functions supported where balls of radius `δ` stay in `U`. -/
theorem lintegral_clockMeasure_locality_of_margin {ν ν' : Measure (Euc d)} [IsLocallyFiniteMeasure ν]
    [IsLocallyFiniteMeasure ν'] {U : Set (Euc d)} (hU : IsOpen U) (h : ν.restrict U = ν'.restrict U)
    {ω : BrownianPath d} (hω : ClockExists ν ω) (hω' : ClockExists ν' ω) {lo hi : ℝ} (hlh : lo < hi)
    {g : Euc d → ℝ} (hg : Continuous g) (hg0 : ∀ y, 0 ≤ g y) {δ : ℝ} (hδ : 0 < δ)
    (hgs : ∀ y, g y ≠ 0 → ball y δ ⊆ U) :
    ∫⁻ t, ENNReal.ofReal ((Ioc lo hi).indicator (fun t => g (ω t.toNNReal)) t) ∂clockMeasure (pcafClock ν ω) =
      ∫⁻ t, ENNReal.ofReal ((Ioc lo hi).indicator (fun t => g (ω t.toNNReal)) t) ∂clockMeasure (pcafClock ν' ω) := by
  have hc : Continuous fun t : ℝ => g (ω t.toNNReal) := hg.comp (ω.continuous.comp continuous_real_toNNReal)
  have h1 := PCAF.tendsto_lintegral_clockMeasure hω hc (fun t => hg0 _) hlh
  have h2 := PCAF.tendsto_lintegral_clockMeasure hω' hc (fun t => hg0 _) hlh
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  have hev : ∀ᶠ k : ℕ in atTop, ((1 : ℝ) / 2) ^ k < δ :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually (gt_mem_nhds hδ)
  filter_upwards [hev] with k hk
  have hhm : Measurable fun t => ENNReal.ofReal ((Ioc lo hi).indicator (fun t => g (ω t.toNNReal)) t) :=
    (hc.measurable.indicator measurableSet_Ioc).ennreal_ofReal
  rw [PCAF.lintegral_clockMeasure_clockApprox (GMCTilings.dyadic_pos k) ω hhm,
    PCAF.lintegral_clockMeasure_clockApprox (GMCTilings.dyadic_pos k) ω hhm]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  by_cases hgt : g (ω t.toNNReal) = 0
  · have : (Ioc lo hi).indicator (fun t => g (ω t.toNNReal)) t = 0 := by
      by_cases ht : t ∈ Ioc lo hi
      · rw [Set.indicator_of_mem ht, hgt]
      · exact Set.indicator_of_notMem ht _
    simp [this]
  · have hsub : ball (ω t.toNNReal) ((1 : ℝ) / 2 ^ k) ⊆ U :=
      (ball_subset_ball (by rw [one_div, ← inv_pow]; simpa using hk.le)).trans (hgs _ hgt)
    rw [← mollDens_restrict (GMCTilings.dyadic_pos k) ν hU.measurableSet (by simpa using hsub),
      ← mollDens_restrict (GMCTilings.dyadic_pos k) ν' hU.measurableSet (by simpa using hsub), h]

/-- Continuous cut-offs `c_j ↑ 1_U` with `c_j ≠ 0 ⟹ B(y, 1/(j+1)) ⊆ U`. -/
noncomputable def innerCut (U : Set (Euc d)) (j : ℕ) (y : Euc d) : ℝ :=
  min 1 ((j + 1) * max 0 (infDist y Uᶜ - 1 / (j + 1)))

theorem continuous_innerCut (U : Set (Euc d)) (j : ℕ) : Continuous (innerCut U j) := by
  unfold innerCut; fun_prop

theorem innerCut_nonneg (U : Set (Euc d)) (j : ℕ) (y : Euc d) : 0 ≤ innerCut U j y := by
  unfold innerCut; exact le_min zero_le_one (mul_nonneg (by positivity) (le_max_left _ _))

theorem ball_subset_of_innerCut_ne_zero {U : Set (Euc d)} {j : ℕ} {y : Euc d} (h : innerCut U j y ≠ 0) :
    ball y (1 / (j + 1)) ⊆ U := by
  have hpos : 1 / ((j : ℝ) + 1) < infDist y Uᶜ := by
    by_contra hle
    push_neg at hle
    apply h
    unfold innerCut
    rw [max_eq_left (by linarith), mul_zero, min_eq_right zero_le_one]
  intro w hw
  by_contra hwU
  have := infDist_le_dist_of_mem (show w ∈ Uᶜ from hwU) (x := y)
  rw [mem_ball, dist_comm] at hw
  linarith

theorem monotone_innerCut (U : Set (Euc d)) (y : Euc d) : Monotone fun j : ℕ => innerCut U j y := by
  intro i j hij
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  unfold innerCut
  refine min_le_min le_rfl (mul_le_mul (by linarith) (max_le_max le_rfl ?_) (le_max_left _ _) (by positivity))
  have : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

theorem iSup_ofReal_innerCut {U : Set (Euc d)} (hU : IsOpen U) (hUu : U ≠ univ) (y : Euc d) :
    ⨆ j : ℕ, ENNReal.ofReal (innerCut U j y) = U.indicator 1 y := by
  by_cases hy : y ∈ U
  · rw [Set.indicator_of_mem hy, Pi.one_apply]
    have hpos : 0 < infDist y Uᶜ :=
      (hU.isClosed_compl.notMem_iff_infDist_pos (nonempty_compl.2 hUu)).1 fun h => h hy
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / infDist y Uᶜ)
    refine le_antisymm (iSup_le fun j => ?_) (le_iSup_of_le N ?_)
    · rw [ENNReal.ofReal_le_one]; exact min_le_left _ _
    · rw [ENNReal.one_le_ofReal]
      unfold innerCut
      have h2 : 2 < ((N : ℝ) + 1) * infDist y Uᶜ := by
        rw [div_lt_iff₀ hpos] at hN; nlinarith
      have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have h3 : 1 / ((N : ℝ) + 1) < infDist y Uᶜ := by
        rw [div_lt_iff₀ hN1]; nlinarith
      rw [max_eq_right (by linarith), min_eq_left]
      rw [mul_sub, mul_one_div_cancel hN1.ne']
      linarith
  · rw [Set.indicator_of_notMem hy]
    have h0 : infDist y Uᶜ = 0 := infDist_zero_of_mem (show y ∈ Uᶜ from hy)
    have : ∀ j : ℕ, innerCut U j y = 0 := fun j => by
      have hj : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      unfold innerCut
      rw [h0, max_eq_left (by linarith), mul_zero, min_eq_right zero_le_one]
    simp [this]

/-- **Locality with margin `0`** (Theorem L2.10(f) on `U` itself): if `ν = ν'` on the open set `U`, then on
`Λ(ν) ∩ Λ(ν')` the measures `1_U(B_u) dF^ν_u` and `1_U(B_u) dF^{ν'}_u` agree. -/
theorem clockMeasure_withDensity_locality_open {ν ν' : Measure (Euc d)} [IsLocallyFiniteMeasure ν]
    [IsLocallyFiniteMeasure ν'] {U : Set (Euc d)} (hU : IsOpen U) (h : ν.restrict U = ν'.restrict U)
    {ω : BrownianPath d} (hω : ClockExists ν ω) (hω' : ClockExists ν' ω) :
    (clockMeasure (pcafClock ν ω)).withDensity (fun u => U.indicator 1 (ω u.toNNReal)) =
      (clockMeasure (pcafClock ν' ω)).withDensity (fun u => U.indicator 1 (ω u.toNNReal)) := by
  have hev : Measurable fun u : ℝ => ω u.toNNReal := (ω.continuous.comp continuous_real_toNNReal).measurable
  by_cases hUu : U = univ
  · have hνν : ν = ν' := by rw [hUu, Measure.restrict_univ, Measure.restrict_univ] at h; exact h
    subst hνν; rfl
  refine Measure.ext_of_Ioc' _ _ (fun a b hab => ?_) (fun a b hab => ?_)
  · rw [withDensity_apply _ measurableSet_Ioc]
    refine ne_top_of_le_ne_top ?_ ((setLIntegral_mono measurable_const fun u _ => ?_).trans_eq
      (setLIntegral_const (Ioc a b) (1 : ℝ≥0∞)))
    · rw [one_mul, PCAF.clockMeasure_Ioc (PCAF.monotone_pcafClock ω) (PCAF.ClockExists.continuous_pcafClock hω)
        (PCAF.ClockExists.pcafClock_ne_top hω)]
      exact ENNReal.ofReal_ne_top
    · by_cases hu : ω u.toNNReal ∈ U <;> simp [hu]
  · rw [withDensity_apply _ measurableSet_Ioc, withDensity_apply _ measurableSet_Ioc]
    have hlim : ∀ (μ : Measure (Euc d)) [IsLocallyFiniteMeasure μ], ClockExists μ ω →
        ∫⁻ u in Ioc a b, U.indicator 1 (ω u.toNNReal) ∂clockMeasure (pcafClock μ ω) =
          ⨆ j : ℕ, ∫⁻ t, ENNReal.ofReal ((Ioc a b).indicator (fun t => innerCut U j (ω t.toNNReal)) t)
            ∂clockMeasure (pcafClock μ ω) := by
      intro μ _ _
      rw [← lintegral_iSup]
      · rw [← lintegral_indicator measurableSet_Ioc]
        refine lintegral_congr fun t => ?_
        by_cases ht : t ∈ Ioc a b
        · rw [Set.indicator_of_mem ht]
          simp_rw [Set.indicator_of_mem ht]
          exact (iSup_ofReal_innerCut hU hUu _).symm
        · rw [Set.indicator_of_notMem ht]
          simp_rw [Set.indicator_of_notMem ht]
          simp
      · intro j
        exact (((continuous_innerCut U j).comp (ω.continuous.comp continuous_real_toNNReal)).measurable.indicator
          measurableSet_Ioc).ennreal_ofReal
      · intro i j hij t
        exact ENNReal.ofReal_le_ofReal (Set.indicator_le_indicator (monotone_innerCut U _ hij))
    rw [hlim ν hω, hlim ν' hω']
    congr 1; funext j
    exact lintegral_clockMeasure_locality_of_margin hU h hω hω' hab (continuous_innerCut U j)
      (innerCut_nonneg U j) (by positivity : (0 : ℝ) < 1 / ((j : ℝ) + 1))
      fun y hy => ball_subset_of_innerCut_ne_zero hy

end LBMHigherDim.Spectral
