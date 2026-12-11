import GMCTilings.Clock.Exists
import GMCTilings.Environment.LBMIncrement

/-!
# Weights (T5 Lemma 6.F(d)) along a path, in increment form

For `ν` locally finite, `f ≥ 0` continuous with compact support, and a path `w` along which both dyadic clocks exist,
`clock (f ν) w` has the increments `f(w_a) (clock ν w b - clock ν w a)` up to the oscillation of `f ∘ w` on `[a, b]`
(`incrementBound_clock_withDensity`). With `eq_of_incrementBound` this is `clock (f ν)_t = ∫_0^t f(w_u) d clock ν w u`.

The proof is T5's: on the approximations, `|(f ν)_ε(x) - f(x) ν_ε(x)| ≤ ω_f(ε) ν_ε(x)` because the mollifier is supported in the
`ε`-ball (`mollDens_withDensity_le`, `le_mollDens_withDensity`), integrated in time and passed to the dyadic limit.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace GMCTilings.Environment

open GMCTilings BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

attribute [local irreducible] mollTest

/-- `f ν` for `f ≥ 0`. -/
noncomputable abbrev wMeas (ν : Measure (Euc d)) (f : Euc d → ℝ≥0) : Measure (Euc d) :=
  ν.withDensity fun y => (f y : ℝ≥0∞)

theorem mollDens_wMeas (ν : Measure (Euc d)) {f : Euc d → ℝ≥0} (hf : Measurable f) (ε : ℝ) (x : Euc d) :
    mollDens (wMeas ν f) ε x = ∫ y, (f y : ℝ) * mollTest ε x y ∂ν := by
  unfold mollDens wMeas
  rw [integral_withDensity_eq_integral_smul hf]
  rfl

/-- The sandwich on the mollified densities. -/
theorem mollDens_wMeas_sandwich (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] {f : Euc d → ℝ≥0} (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) (x : Euc d) {c η : ℝ} (h : ∀ y, ‖y - x‖ < ε → |(f y : ℝ) - c| ≤ η) :
    (c - η) * mollDens ν ε x ≤ mollDens (wMeas ν f) ε x ∧ mollDens (wMeas ν f) ε x ≤ (c + η) * mollDens ν ε x := by
  rw [mollDens_wMeas ν hf.measurable]
  have hI : Integrable (mollTest ε x) ν := integrable_mollTest_measure ν ε x
  have hfr : Continuous fun y => (f y : ℝ) := NNReal.continuous_coe.comp hf
  have hIf : Integrable (fun y => (f y : ℝ) * mollTest ε x y) ν :=
    (hfr.mul (mollTest ε x).continuous).integrable_of_hasCompactSupport
      ((mollTest ε x).hasCompactSupport.mul_left)
  have hpt : ∀ y, (c - η) * mollTest ε x y ≤ (f y : ℝ) * mollTest ε x y ∧
      (f y : ℝ) * mollTest ε x y ≤ (c + η) * mollTest ε x y := by
    intro y
    have h0 := mollTest_nonneg hε x y
    by_cases hy : ‖y - x‖ < ε
    · have := abs_le.1 (h y hy)
      exact ⟨mul_le_mul_of_nonneg_right (by linarith) h0, mul_le_mul_of_nonneg_right (by linarith) h0⟩
    · rw [mollTest_eq_zero hε (not_lt.1 hy)]
      simp
  unfold mollDens
  rw [← integral_const_mul, ← integral_const_mul]
  exact ⟨integral_mono (hI.const_mul _) hIf fun y => (hpt y).1, integral_mono hIf (hI.const_mul _) fun y => (hpt y).2⟩

theorem clockApprox_sub (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] {ε : ℝ} (hε : 0 < ε) (w : BrownianPath d) (a b : ℝ≥0) :
    clockApprox ν ε w b - clockApprox ν ε w a = ∫ u in (a : ℝ)..b, mollDens ν ε (w u.toNNReal) := by
  have hc : Continuous fun u : ℝ => mollDens ν ε (w u.toNNReal) :=
    (continuous_mollDens_comp ν hε w).comp continuous_real_toNNReal
  rw [clockApprox_eq_timeIntegral, clockApprox_eq_timeIntegral, timeIntegral, timeIntegral]
  exact intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)

/-- The sandwich on the approximate clocks over `[a, b]`. -/
theorem clockApprox_wMeas_sandwich (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] {f : Euc d → ℝ≥0} (hf : Continuous f)
    [IsLocallyFiniteMeasure (wMeas ν f)] {ε : ℝ} (hε : 0 < ε) (w : BrownianPath d) {a b : ℝ≥0} (hab : a ≤ b) {c η : ℝ}
    (h : ∀ u ∈ Icc a b, ∀ y, ‖y - w u‖ < ε → |(f y : ℝ) - c| ≤ η) :
    (c - η) * (clockApprox ν ε w b - clockApprox ν ε w a) ≤ clockApprox (wMeas ν f) ε w b - clockApprox (wMeas ν f) ε w a ∧
      clockApprox (wMeas ν f) ε w b - clockApprox (wMeas ν f) ε w a ≤ (c + η) * (clockApprox ν ε w b - clockApprox ν ε w a) := by
  rw [clockApprox_sub ν hε, clockApprox_sub (wMeas ν f) hε, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  have hc : Continuous fun u : ℝ => mollDens ν ε (w u.toNNReal) :=
    (continuous_mollDens_comp ν hε w).comp continuous_real_toNNReal
  have hc' : Continuous fun u : ℝ => mollDens (wMeas ν f) ε (w u.toNNReal) :=
    (continuous_mollDens_comp (wMeas ν f) hε w).comp continuous_real_toNNReal
  have hab' : (a : ℝ) ≤ b := NNReal.coe_le_coe.2 hab
  have hmem : ∀ u ∈ Icc (a : ℝ) b, u.toNNReal ∈ Icc a b := by
    intro u hu
    refine ⟨?_, ?_⟩
    · rw [← Real.toNNReal_coe (r := a)]; exact Real.toNNReal_le_toNNReal hu.1
    · rw [← Real.toNNReal_coe (r := b)]; exact Real.toNNReal_le_toNNReal hu.2
  refine ⟨intervalIntegral.integral_mono_on hab' ((hc.intervalIntegrable _ _).const_mul _) (hc'.intervalIntegrable _ _)
    fun u hu => (mollDens_wMeas_sandwich ν hf hε _ (h _ (hmem u hu))).1,
    intervalIntegral.integral_mono_on hab' (hc'.intervalIntegrable _ _) ((hc.intervalIntegrable _ _).const_mul _)
    fun u hu => (mollDens_wMeas_sandwich ν hf hε _ (h _ (hmem u hu))).2⟩

/-- **T5 Lemma 6.F(d), increment form**: along a path where both dyadic clocks exist. -/
theorem incrementBound_clock_wMeas (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] {f : Euc d → ℝ≥0} (hf : Continuous f)
    (hfc : HasCompactSupport f) [IsLocallyFiniteMeasure (wMeas ν f)] {w : BrownianPath d} (hν : ClockExists ν w)
    (hνf : ClockExists (wMeas ν f) w) :
    IncrementBound (fun u => (f (w u) : ℝ)) (fun t => (clock ν w t : ℝ)) (fun t => (clock (wMeas ν f) w t : ℝ)) := by
  intro a b hab η hη
  set F : ℝ≥0 → ℝ := fun t => (clock ν w t : ℝ) with hF
  set K : ℝ≥0 → ℝ := fun t => (clock (wMeas ν f) w t : ℝ) with hK
  set c : ℝ := (f (w a) : ℝ) with hc
  set A : ℕ → ℝ≥0 → ℝ := fun k => clockApprox ν ((1 / 2) ^ k) w with hA
  set B : ℕ → ℝ≥0 → ℝ := fun k => clockApprox (wMeas ν f) ((1 / 2) ^ k) w with hB
  have hΔ : 0 ≤ F b - F a := sub_nonneg.2 (by simp only [hF]; exact_mod_cast hν.monotone hab)
  have hfr : Continuous fun y => (f y : ℝ) := NNReal.continuous_coe.comp hf
  have hfrc : HasCompactSupport fun y => (f y : ℝ) := hfc.comp_left NNReal.coe_zero
  have huc : UniformContinuous fun y => (f y : ℝ) := hfr.uniformContinuous_of_tendsto_cocompact hfrc.is_zero_at_infty
  have key : ∀ η' : ℝ, η < η' → |K b - K a - c * (F b - F a)| ≤ η' * (F b - F a) := by
    intro η' hη'
    obtain ⟨ε₀, hε₀, hU⟩ := Metric.uniformContinuous_iff.1 huc (η' - η) (by linarith)
    have hev : ∀ᶠ k : ℕ in atTop, (1 / 2 : ℝ) ^ k < ε₀ :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually (gt_mem_nhds hε₀)
    have hsand : ∀ᶠ k : ℕ in atTop, (c - η') * (A k b - A k a) ≤ B k b - B k a ∧
        B k b - B k a ≤ (c + η') * (A k b - A k a) := by
      filter_upwards [hev] with k hk
      refine clockApprox_wMeas_sandwich ν hf (dyadic_pos k) w hab fun u hu y hy => ?_
      have h1 : dist y (w u) < ε₀ := by rw [dist_eq_norm]; exact hy.trans hk
      have h2 := hU h1
      rw [Real.dist_eq] at h2
      have h3 : |(f (w u) : ℝ) - c| ≤ η := hη u hu
      calc |(f y : ℝ) - c| = |((f y : ℝ) - f (w u)) + ((f (w u) : ℝ) - c)| := by ring_nf
        _ ≤ |(f y : ℝ) - f (w u)| + |(f (w u) : ℝ) - c| := abs_add_le _ _
        _ ≤ η' := by linarith
    have tA : Tendsto (fun k => A k b - A k a) atTop (𝓝 (F b - F a)) := (hν.tendsto b).sub (hν.tendsto a)
    have tB : Tendsto (fun k => B k b - B k a) atTop (𝓝 (K b - K a)) := (hνf.tendsto b).sub (hνf.tendsto a)
    have l1 : (c - η') * (F b - F a) ≤ K b - K a :=
      le_of_tendsto_of_tendsto (tA.const_mul _) tB (hsand.mono fun k hk => hk.1)
    have l2 : K b - K a ≤ (c + η') * (F b - F a) :=
      le_of_tendsto_of_tendsto tB (tA.const_mul _) (hsand.mono fun k hk => hk.2)
    rw [abs_le]
    constructor <;> nlinarith
  have ht : Tendsto (fun n : ℕ => (η + 1 / ((n : ℝ) + 1)) * (F b - F a)) atTop (𝓝 ((η + 0) * (F b - F a))) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_add η).mul_const _
  rw [add_zero] at ht
  refine ge_of_tendsto' ht fun n => key _ ?_
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

end GMCTilings.Environment
