import LBMHigherDim.Spectral.Stieltjes

/-!
# Proposition L3.6(c): strict increase of the clock of `µ̄` (blueprint L3, Proposition L3.6(c), (B3) for `h̄`)

* `measure_singleton_eq_zero_of_isKatoPB`: a `𝒦_pb` measure has no atoms (`d ≥ 2`, exponent `> d − 2 ≥ 0`).
* `ae_strictMono_withDensity_logDensity` (deterministic in the measure): if `F^µ` is strictly increasing `P_x`-a.s. and
  `µ, φ_β µ ∈ 𝒦_pb`, then `F^{φ_β µ}` is strictly increasing `P_x`-a.s. (Lemma L3.4(b); `{s : B_s = 0}` is `dF^µ`-null).
* `ae_isAdmissible_specGMC`: on the canonical field, a.s. `µ̄` is admissible (Lemma L3.3 and the above, from (B3) for
  `µ_h`, `GMCStrictMonoInput`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric

variable {d : ℕ}

/-- A `𝒦_pb` measure has no atoms. -/
theorem measure_singleton_eq_zero_of_isKatoPB (hd : 2 ≤ d) {μ : Measure (Euc d)} (hμ : IsKatoPB μ) (y : Euc d) :
    μ {y} = 0 := by
  obtain ⟨-, a, ha, hpow⟩ := hμ
  have ha0 : 0 < a := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                         linarith
  obtain ⟨C, hC⟩ := hpow (‖y‖ + 1) (by positivity)
  have hy : y ∈ closedBall (0 : Euc d) (‖y‖ + 1) := by rw [mem_closedBall, dist_zero_right]; linarith
  have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (C * r ^ a)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => C * r ^ a) (𝓝 0) (𝓝 (C * (0 : ℝ) ^ a)) :=
      (Real.continuousAt_rpow_const 0 a (Or.inr ha0.le)).tendsto.const_mul C
    rw [Real.zero_rpow ha0.ne', mul_zero] at h1
    simpa using ENNReal.tendsto_ofReal (h1.mono_left nhdsWithin_le_nhds)
  refine le_antisymm (ge_of_tendsto hlim ?_) (zero_le : (0 : ℝ≥0∞) ≤ _)
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with r hr
  exact (measure_mono (singleton_subset_iff.2 (mem_ball_self hr.1))).trans (hC y hy r hr)

theorem logDensity_ne_zero {α β : ℝ} {y : Euc d} (hy : y ≠ 0) : logDensity α β y ≠ 0 := by
  rw [logDensity_of_ne hy, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact Real.rpow_pos_of_pos (norm_pos_iff.2 hy) _

/-- **Proposition L3.6(c), deterministic form**: strict increase passes from `F^µ` to `F^{φ_β µ}`. -/
theorem ae_strictMono_withDensity_logDensity (hd : 2 ≤ d) {μ : Measure (Euc d)} (hμ : IsKatoPB μ) (α β : ℝ)
    (hν : IsKatoPB (μ.withDensity (logDensity α β))) (x : Euc d)
    (hinc : ∀ᵐ ω ∂(bm x), StrictMono (pcafClock μ ω)) :
    ∀ᵐ ω ∂(bm x), StrictMono (pcafClock (μ.withDensity (logDensity α β)) ω) := by
  have := hμ.1
  have := hν.1
  filter_upwards [ae_pcafClock_logDensity hd hμ α β hν x, hinc,
    ae_clockMeasure_preimage_eq_zero hd hμ (measurableSet_singleton (0 : Euc d))
      (measure_singleton_eq_zero_of_isKatoPB hd hμ 0) x,
    PCAF.ae_clockExists hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hμ x,
    PCAF.ae_clockExists hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hν x] with ω h1 h2 h3 h4 h5
  intro t t' htt'
  set m := clockMeasure (pcafClock μ ω) with hm
  have hmeas : Measurable fun s : ℝ => logDensity α β (ω s.toNNReal) :=
    (measurable_logDensity α β).comp (ω.continuous.comp continuous_real_toNNReal).measurable
  have hsplit : pcafClock (μ.withDensity (logDensity α β)) ω t' = pcafClock (μ.withDensity (logDensity α β)) ω t +
      ∫⁻ s in Ioc (t : ℝ) t', logDensity α β (ω s.toNNReal) ∂m := by
    rw [h1 t', h1 t, ← Ioc_union_Ioc_eq_Ioc t.coe_nonneg (by exact_mod_cast htt'.le),
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
  rw [hsplit]
  refine ENNReal.lt_add_right (PCAF.ClockExists.pcafClock_ne_top h5 t) ?_
  intro h0
  rw [setLIntegral_eq_zero_iff measurableSet_Ioc hmeas] at h0
  have hpos : 0 < m (Ioc (t : ℝ) t') := by
    rw [hm, PCAF.clockMeasure_Ioc (PCAF.monotone_pcafClock ω) (PCAF.ClockExists.continuous_pcafClock h4)
      (PCAF.ClockExists.pcafClock_ne_top h4), ENNReal.ofReal_pos, sub_pos]
    simp only [PCAF.pathReal, Real.toNNReal_coe]
    exact (ENNReal.toReal_lt_toReal (PCAF.ClockExists.pcafClock_ne_top h4 t)
      (PCAF.ClockExists.pcafClock_ne_top h4 t')).2 (h2 htt')
  refine hpos.ne' (le_antisymm ?_ (zero_le : (0 : ℝ≥0∞) ≤ _))
  have h0' : m (Ioc (t : ℝ) t' ∩ {s | logDensity α β (ω s.toNNReal) ≠ 0}) = 0 := by
    have := ae_iff.1 h0
    refine measure_mono_null (fun s hs => ?_) this
    exact fun h => hs.2 (h hs.1)
  calc m (Ioc (t : ℝ) t') ≤ m (Ioc (t : ℝ) t' ∩ {s | logDensity α β (ω s.toNNReal) ≠ 0}) +
        m {s : ℝ | ω s.toNNReal ∈ ({0} : Set (Euc d))} := by
        refine (measure_mono fun s hs => ?_).trans (measure_union_le _ _)
        by_cases h : ω s.toNNReal = 0
        · exact Or.inr h
        · exact Or.inl ⟨hs, logDensity_ne_zero h⟩
    _ = 0 := by rw [h0', h3, add_zero]

/-- **Lemma 5.8** (via LBM-MOM2's Lemma A.2, `n = ∞`): a.s. `µ_h ∈ 𝒦_pb`, on the canonical field. -/
theorem ae_isKatoPB_lbmGMC_canon {γ : ℝ} (hγ : Subcritical d γ)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ)) :
    ∀ᵐ g ∂(normLGFLaw d), IsKatoPB (lbmGMC d γ g) := by
  have hd := hγ.two_le
  have hP := (normLGFLaw_spec d hd).1
  have hh := (normLGFLaw_spec d hd).2.1
  filter_upwards [ae_isLocalPowerBound_canonGMC_of_subcritical hd hL1 hγ.alpha_pos (alpha_lt_sqrt hγ) hh] with g hg
  have h1 := hγ.sub_two_lt_aAlpha
  exact ⟨isLocallyFiniteMeasure_canonGMC hd _ g, _, (by linarith : (d : ℝ) - 2 <
    ((d : ℝ) - 2 + (d + GMCTilings.alpha d γ ^ 2 / 2 - Real.sqrt (2 * d) * GMCTilings.alpha d γ)) / 2), hg _ (by linarith)⟩

/-- **Proposition L3.6(c)** with Lemma L3.3, on the canonical field: a.s. `µ̄` is admissible (`𝒦_pb`, and the clock is
strictly increasing from every start). Inputs: (B3) for `µ_h` (`GMCStrictMonoInput`), Lemma A.4, the `L¹` phase. -/
theorem ae_isAdmissible_specGMC {γ : ℝ} (hγ : Subcritical d γ)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ))
    (hA4 : OriginBallBoundInput d (GMCTilings.alpha d γ)) (hB3 : GMCStrictMonoInput d γ) {β : ℝ}
    (hβ : β < GMCTilings.coupling d γ) :
    ∀ᵐ g ∂(normLGFLaw d), IsAdmissible (specGMC d γ β g) := by
  have hd := hγ.two_le
  filter_upwards [ae_isKatoPB_specGMC hγ hL1 hA4 hβ, ae_isKatoPB_lbmGMC_canon hγ hL1, hB3] with g hK hK0 hinc
  refine ⟨hK.1, fun x => ?_⟩
  have hK' := hK.1
  rw [specGMC_eq] at hK' ⊢
  exact ae_strictMono_withDensity_logDensity hd hK0 _ β hK' x (hinc x)

end LBMHigherDim
