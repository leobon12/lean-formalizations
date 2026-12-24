import ThickPoints.LaDefs

/-! Bands of a smooth kernel: concentration and Borel–Cantelli. A sequence of positive variables whose logarithms have Gaussian tails of variance `ξ² t_n` has almost surely the exponent of its medians. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open HigherDimLFPP HigherDimLFPP.Conc HigherDimLQGMetric.DGZ
open PositiveQMetric

namespace ThickPoints.La

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Borel–Cantelli for Gaussian tails of variance `ξ² t_n` at the distance `ε t_n`. -/
theorem ae_tendsto_div_zero (X : ℕ → Ω → ℝ) (μ : ℕ → ℝ) {ξ : ℝ} (hξ : 0 < ξ)
    (htail : ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → P {ω | t ≤ |X n ω - μ n|} ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * ξ ^ 2 * (n * Real.log 2))))) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (X n ω - μ n) / (n * Real.log 2)) atTop (𝓝 0) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have key : ∀ m : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ {ω | 1 / ((m : ℝ) + 1) * (n * Real.log 2) ≤ |X n ω - μ n|} := by
    intro m
    set ε : ℝ := 1 / ((m : ℝ) + 1) with hε
    have hε0 : 0 < ε := by positivity
    set c : ℝ := ε ^ 2 * Real.log 2 / (2 * ξ ^ 2) with hc
    have hc0 : 0 < c := by positivity
    refine ae_eventually_notMem (ne_top_of_le_ne_top (b := ∑' n : ℕ, ENNReal.ofReal (2 * Real.exp (-c) ^ n)) ?_ (ENNReal.tsum_le_tsum fun n => ?_))
    · have hs : Summable fun n : ℕ => 2 * Real.exp (-c) ^ n :=
        (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))).mul_left 2
      exact hs.tsum_ofReal_ne_top
    · refine (htail n _ (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [← Real.exp_nat_mul]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_of_eq ?_)) (by norm_num)
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        rw [hc]; field_simp
  filter_upwards [ae_all_iff.mpr key] with ω h
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  filter_upwards [h m, eventually_ge_atTop 1] with n hn hn1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  have ht : 0 < (n : ℝ) * Real.log 2 := by positivity
  have hn2 : |X n ω - μ n| < 1 / ((m : ℝ) + 1) * (n * Real.log 2) := by simpa using hn
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos ht, div_lt_iff₀ ht]
  exact hn2.trans (mul_lt_mul_of_pos_right hm ht)

/-- The logarithm of the median is within `O(√t_n)` of the centre of the tail. -/
theorem tendsto_median_div_zero [IsProbabilityMeasure P] (D : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (D n)) (hpos : ∀ n ω, 0 < D n ω) (μ : ℕ → ℝ) {ξ : ℝ} (hξ : 0 < ξ)
    (htail : ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → P {ω | t ≤ |Real.log (D n ω) - μ n|} ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * ξ ^ 2 * (n * Real.log 2))))) :
    Tendsto (fun n : ℕ => (Real.log (LQGMetric.lowerQuantile (P.map (D n)) (ENNReal.ofReal (1 / 2))) - μ n) / (n * Real.log 2)) atTop (𝓝 0) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlim : Tendsto (fun n : ℕ => quantileConst (1 / 2) * ξ * (√((n : ℝ) * Real.log 2))⁻¹) atTop (𝓝 0) := by
    rw [← mul_zero (quantileConst (1 / 2) * ξ)]
    exact ((Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hl)).inv_tendsto_atTop).const_mul _
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  have ht : 0 < (n : ℝ) * Real.log 2 := by positivity
  have hs : 0 < √((n : ℝ) * Real.log 2) := Real.sqrt_pos.mpr ht
  have hsq : √((n : ℝ) * Real.log 2) * √((n : ℝ) * Real.log 2) = n * Real.log 2 := Real.mul_self_sqrt ht.le
  have h := log_quantile_mean_window_of_gaussian_tail (P := P) (hm n).aemeasurable (ae_of_all _ (hpos n)) (μ := μ n) (σ := ξ * √((n : ℝ) * Real.log 2)) (by positivity)
    (fun t h0 => by
      have := htail n t h0
      rwa [show 2 * ξ ^ 2 * ((n : ℝ) * Real.log 2) = 2 * (ξ * √((n : ℝ) * Real.log 2)) ^ 2 by rw [mul_pow, Real.sq_sqrt ht.le]; ring] at this)
    (q := 1 / 2) (by norm_num) (by norm_num)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos ht, div_le_iff₀ ht]
  refine h.trans (le_of_eq ?_)
  calc quantileConst (1 / 2) * (ξ * √((n : ℝ) * Real.log 2))
      = quantileConst (1 / 2) * ξ * (√((n : ℝ) * Real.log 2))⁻¹ * (√((n : ℝ) * Real.log 2) * √((n : ℝ) * Real.log 2)) := by field_simp
    _ = _ := by rw [hsq]

/-- **The almost sure exponent is the exponent of the medians.** -/
theorem ae_tendsto_sub_median [IsProbabilityMeasure P] (D : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (D n)) (hpos : ∀ n ω, 0 < D n ω) (μ : ℕ → ℝ) {ξ : ℝ} (hξ : 0 < ξ)
    (htail : ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → P {ω | t ≤ |Real.log (D n ω) - μ n|} ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * ξ ^ 2 * (n * Real.log 2))))) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (Real.log (D n ω) - Real.log (LQGMetric.lowerQuantile (P.map (D n)) (ENNReal.ofReal (1 / 2)))) / (n * Real.log 2)) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_div_zero (fun n ω => Real.log (D n ω)) μ hξ htail] with ω h
  have := h.sub (tendsto_median_div_zero D hm hpos μ hξ htail)
  rw [sub_zero] at this
  exact this.congr fun n => by ring

/-- `log (1 / 2^{-n}) = t_n`. -/
theorem log_one_div_pow (n : ℕ) : Real.log (1 / (2 : ℝ)⁻¹ ^ n) = n * Real.log 2 := by
  rw [one_div, ← inv_pow, inv_inv, Real.log_pow]

end ThickPoints.La
