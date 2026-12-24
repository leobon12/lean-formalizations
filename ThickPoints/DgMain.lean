import ThickPoints.DgBalls
import LBMHigherDim.GMC.Mart.BallBound

/-!
# D9: the chaos has local dimension at least `d - b²/2` at almost every point

`ae_forall_ae_eventually_canonGMC_ball_le`: for every normalized log-correlated field on any probability
space; `main_D9 : StD9` for the canonical field. `ae_forall_ae_eventually_canonGMC_ball_le_rpow`: the same
for all small radii instead of dyadic ones.
-/

open Set MeasureTheory Filter Topology Metric
open scoped ENNReal

namespace ThickPoints.Dg

open LBMHigherDim HigherDimLQGMetric

variable {d : ℕ}

/-- One exponent `s < d - b²/2`. -/
theorem ae_ae_eventually_canonGMC_ball_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hh : IsNormalizedLGF h P) (hd : 2 ≤ d) {b : ℝ} (hb : 0 < b) (hb2 : b ^ 2 < 2 * d)
    {s : ℝ} (hs : s < d - b ^ 2 / 2) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂(canonGMC b (h ω)), ∀ᶠ n : ℕ in atTop,
      canonGMC b (h ω) (ball x ((1 / 2 : ℝ) ^ n)) ≤ ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ s) := by
  have hb0 : 0 < b ^ 2 := by positivity
  set m := min (d - b ^ 2 / 2 - s) (d - b ^ 2 / 2) with hm
  have hm0 : 0 < m := lt_min (by linarith) (by linarith)
  have hp : 0 < m / b ^ 2 := by positivity
  have hpb : m / b ^ 2 * b ^ 2 = m := div_mul_cancel₀ _ hb0.ne'
  have h1 : m ≤ d - b ^ 2 / 2 - s := min_le_left _ _
  have h2 : m ≤ d - b ^ 2 / 2 := min_le_right _ _
  refine ae_ae_eventually_ball_le (fun ω => canonGMC b (h ω)) (p := m / b ^ 2)
    (ξ := xiExp d (b ^ 2) (1 + m / b ^ 2)) hp ?_ fun R => ?_
  · have e : xiExp d (b ^ 2) (1 + m / b ^ 2) = d + m / b ^ 2 * (d - b ^ 2 / 2 - m / 2) := by
      rw [xiExp]; field_simp; ring
    rw [e]
    gcongr
    linarith
  · obtain ⟨K, -, hK⟩ := exists_lintegral_canonGMC_ball_rpow_le' hd hb hb2 hh (q := 1 + m / b ^ 2)
      (by linarith) (by nlinarith) R
    exact ⟨K, fun z hz r hr hr1 => ⟨((Measure.measurable_coe measurableSet_ball).comp
      ((measurable_canonGMC' b).comp hh.1.measurable)).aemeasurable, hK z hz r hr hr1⟩⟩

theorem sq_lt_of_lt_sqrt {b : ℝ} (hb : 0 < b) (hb' : b < √(2 * d)) : b ^ 2 < 2 * d :=
  (Real.lt_sqrt hb.le).1 hb'

/-- **D9 for every normalized log-correlated field.** -/
theorem ae_forall_ae_eventually_canonGMC_ball_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsNormalizedLGF h P) (hd : 2 ≤ d) {b : ℝ} (hb : 0 < b)
    (hb' : b < √(2 * d)) :
    ∀ᵐ ω ∂P, ∀ s : ℝ, s < d - b ^ 2 / 2 → ∀ᵐ x ∂(canonGMC b (h ω)), ∀ᶠ n : ℕ in atTop,
      canonGMC b (h ω) (ball x ((1 / 2 : ℝ) ^ n)) ≤ ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ s) := by
  have hq : ∀ᵐ ω ∂P, ∀ s : ℚ, (s : ℝ) < d - b ^ 2 / 2 → ∀ᵐ x ∂(canonGMC b (h ω)), ∀ᶠ n : ℕ in atTop,
      canonGMC b (h ω) (ball x ((1 / 2 : ℝ) ^ n)) ≤ ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ (s : ℝ)) := by
    rw [ae_all_iff]
    intro s
    by_cases hs : (s : ℝ) < d - b ^ 2 / 2
    · filter_upwards [ae_ae_eventually_canonGMC_ball_le hh hd hb (sq_lt_of_lt_sqrt hb hb') hs] with ω hω _ using hω
    · exact ae_of_all _ fun ω h => absurd h hs
  filter_upwards [hq] with ω hω s hs
  obtain ⟨q, hsq, hq'⟩ := exists_rat_btwn hs
  filter_upwards [hω q hq'] with x hx
  filter_upwards [hx] with n hn
  refine hn.trans (ENNReal.ofReal_le_ofReal ?_)
  exact Real.rpow_le_rpow_of_exponent_ge (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) hsq.le

/-- **The step D9.** -/
theorem main_D9 : StD9 := fun d hd _ hb hb' =>
  have : IsProbabilityMeasure (normLGFLaw d) := (normLGFLaw_spec_holds d hd).1
  ae_forall_ae_eventually_canonGMC_ball_le (h := id) (normLGFLaw_spec_holds d hd).2.1 hd hb hb'

/-- From dyadic radii to all small radii, with a slightly smaller exponent. -/
theorem eventually_ball_le_of_dyadic (ν : Measure (Sp d)) (x : Sp d) {s s' : ℝ} (hs : s < s')
    (h : ∀ᶠ n : ℕ in atTop, ν (ball x ((1 / 2 : ℝ) ^ n)) ≤ ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ s')) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ν (ball x r) ≤ ENNReal.ofReal (r ^ s) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have hη : 0 < s' - s := by linarith
  have hlim : Tendsto (fun r : ℝ => 2 ^ |s'| * r ^ (s' - s)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (s' - s) (Or.inr hη.le)).tendsto
    rw [Real.zero_rpow hη.ne'] at this
    simpa using (this.mono_left nhdsWithin_le_nhds).const_mul (2 ^ |s'|)
  filter_upwards [hlim.eventually (gt_mem_nhds one_pos), self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds (show (0 : ℝ) < (1 / 2) ^ N by positivity))] with r hr hr0 hrN
  have hr0 : 0 < r := hr0
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one hr0
    (hrN.le.trans (pow_le_one₀ (by norm_num) (by norm_num))) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  have hNn : N ≤ n := by
    by_contra hlt
    exact absurd (hrN.trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show n + 1 ≤ N by omega)))
      (not_lt.2 hn1.le)
  refine (measure_mono (ball_subset_ball hn2)).trans ((hN n hNn).trans (ENNReal.ofReal_le_ofReal ?_))
  have hq0 : 0 < (1 / 2 : ℝ) ^ n / r := by positivity
  have hq1 : 1 ≤ (1 / 2 : ℝ) ^ n / r := (one_le_div hr0).2 hn2
  have hq2 : (1 / 2 : ℝ) ^ n / r ≤ 2 := by
    rw [div_le_iff₀ hr0]; rw [pow_succ] at hn1; linarith
  calc ((1 / 2 : ℝ) ^ n) ^ s' = ((1 / 2 : ℝ) ^ n / r) ^ s' * r ^ s' := by
        rw [← Real.mul_rpow hq0.le hr0.le, div_mul_cancel₀ _ hr0.ne']
    _ ≤ 2 ^ |s'| * r ^ s' := by
        gcongr
        exact (Real.rpow_le_rpow_of_exponent_le hq1 (le_abs_self s')).trans
          (Real.rpow_le_rpow hq0.le hq2 (abs_nonneg _))
    _ = (2 ^ |s'| * r ^ (s' - s)) * r ^ s := by
        rw [mul_assoc, ← Real.rpow_add hr0]; congr 2; ring
    _ ≤ 1 * r ^ s := by gcongr
    _ = r ^ s := one_mul _

/-- **D9 for all small radii.** -/
theorem ae_forall_ae_eventually_canonGMC_ball_le_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsNormalizedLGF h P) (hd : 2 ≤ d) {b : ℝ} (hb : 0 < b)
    (hb' : b < √(2 * d)) :
    ∀ᵐ ω ∂P, ∀ s : ℝ, s < d - b ^ 2 / 2 → ∀ᵐ x ∂(canonGMC b (h ω)), ∀ᶠ r : ℝ in 𝓝[>] 0,
      canonGMC b (h ω) (ball x r) ≤ ENNReal.ofReal (r ^ s) := by
  filter_upwards [ae_forall_ae_eventually_canonGMC_ball_le hh hd hb hb'] with ω hω s hs
  obtain ⟨s', h1, h2⟩ := exists_between hs
  filter_upwards [hω s' h2] with x hx using eventually_ball_le_of_dyadic _ x h1 hx

end ThickPoints.Dg
