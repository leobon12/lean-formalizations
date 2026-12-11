import PositiveQMetric.S04.Crossing
import HigherDimLQGMetric.DGZ.ConcentrationFunctionals
import HigherDimLQGMetric.DGZ.FunctionalsMeas
import HigherDimLFPP.Exist.CrudeBounds

/-!
# SV-04.1 and SV-04.3: reference crossing random variables

Paper Lemma 4.1 and (4.4), text lines 892–949. The real random variable below
is characterized by the exact closed-cube path infimum proved in `Crossing`.
No atomlessness or uniqueness of medians is assumed. Sharp Gaussian bands
are the only probabilistic model used in this module.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open HigherDimLFPP HigherDimLFPP.Conc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (cbox obox)

namespace PositiveQMetric

/-- The reference crossing `T_n`, with model/field kept as an argument. -/
def crossingDistance {d : ℕ} {Ω : Type*} (ξ : ℝ)
    (Y : ℕ → Space d → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  acrossDist ξ (fun z => Y n z ω) 0 2 1

/-- The lower crossing quantile; the public level is an interior real level. -/
def crossingQuantile {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ℝ) (Y : ℕ → Space d → Ω → ℝ) (q : ℝ) (n : ℕ) : ℝ :=
  LQGMetric.lowerQuantile (P.map (crossingDistance ξ Y n)) (ENNReal.ofReal q)

/-- The lower median `ĉ_n`; its definition does not choose a median. -/
def crossingMedian {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ℝ) (Y : ℕ → Space d → Ω → ℝ) (n : ℕ) : ℝ :=
  crossingQuantile P ξ Y (1 / 2) n

/-- The crossing log median `a_n`, distinct from the pinned point normalizer. -/
def crossingLogMedian {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ℝ) (Y : ℕ → Space d → Ω → ℝ) (n : ℕ) : ℝ :=
  Real.log (crossingMedian P ξ Y n)

theorem crossingDistance_characterization {d : ℕ} (hd : 3 ≤ d) {Ω : Type*}
    (ξ : ℝ) (Y : ℕ → Space d → Ω → ℝ) (n : ℕ) (ω : Ω)
    (hc : Continuous fun z => Y n z ω) :
    weightedSetDistanceIn ξ (fun z => Y n z ω) (cbox 0 2) (cbox 0 1) (lsph 0 2) =
      ENNReal.ofReal (crossingDistance ξ Y n ω) :=
  closed_crossing_eq_ofReal_acrossDist (by omega) ξ hc 0 (by norm_num) (by norm_num)

theorem crossingDistance_pos {d : ℕ} (hd : 3 ≤ d) {Ω : Type*}
    (ξ : ℝ) (Y : ℕ → Space d → Ω → ℝ) (n : ℕ) (ω : Ω)
    (hc : Continuous fun z => Y n z ω) : 0 < crossingDistance ξ Y n ω :=
  acrossDist_pos (by omega) hc (by norm_num) (by norm_num)

theorem measurable_crossingDistance {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ξ : ℝ) (Y : ℕ → Space d → Ω → ℝ) (n : ℕ)
    (hc : ∀ ω, Continuous fun z => Y n z ω) (hm : ∀ z, Measurable (Y n z)) :
    Measurable (crossingDistance ξ Y n) := measurable_acrossDist hc hm ξ 0 2 1

theorem crossingQuantile_pos {d : ℕ} (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ℝ) (Y : ℕ → Space d → Ω → ℝ)
    (n : ℕ) (hc : ∀ ω, Continuous fun z => Y n z ω) (hm : ∀ z, Measurable (Y n z))
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < crossingQuantile P ξ Y q n :=
  lowerQuantile_map_pos (measurable_crossingDistance ξ Y n hc hm).aemeasurable
    (ae_of_all _ fun ω => crossingDistance_pos hd ξ Y n ω (hc ω))
    (ENNReal.ofReal_pos.mpr hq0) (ENNReal.ofReal_lt_one.mpr hq1)

/-- The sharp field at depth zero vanishes simultaneously at all spatial
points. Hence its reference crossing is exactly one almost surely. -/
theorem crossingDistance_zero_band_ae {d : ℕ} (hd : 3 ≤ d) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) (ξ : ℝ)
    {Y : ℕ → Space d → Ω → ℝ}
    (hY : HigherDimLFPP.IsBandVersion P W K.1 1 1 (Y 0)) :
    crossingDistance ξ Y 0 =ᵐ[P] fun _ => 1 := by
  have hzero : HigherDimLFPP.IsBandVersion P W K.1 1 1 (fun _ _ => 0) := by
    refine ⟨fun _ => continuous_const, fun _ => measurable_const, fun x => ?_⟩
    have hnorm : ‖bandVec K.1 1 1 x‖ = 0 := by
      have hh := norm_bandVec_sq K.2 (a := 1) (b := 1) zero_lt_one le_rfl x
      norm_num at hh
      rw [hh, norm_zero]
    have hh := hW.ae_eq_zero_of_norm_eq_zero (fun _ : Fin 1 => bandVec K.1 1 1 x)
      (fun _ => (1 : ℝ)) (by simpa using hnorm)
    filter_upwards [hh] with ω hω
    simpa using hω.symm
  have hbase : acrossDist ξ (fun _ : Space d => 0) 0 2 1 = 1 := by
    have hh := closed_reference_crossing_zero_field (by omega : 0 < d) ξ
    rw [closed_crossing_eq_ofReal_acrossDist (by omega) ξ continuous_const 0
      (by norm_num) (by norm_num)] at hh
    have hh' := congrArg ENNReal.toReal hh
    simpa only [ENNReal.toReal_ofReal (acrossDist_nonneg ξ (fun _ : Space d => 0) 0 2 1),
      ENNReal.toReal_one] using hh'
  filter_upwards [hY.ae_eq_forall hzero] with ω hω
  have he : (fun z => Y 0 z ω) = fun _ => 0 := funext hω
  simpa only [crossingDistance, he] using hbase

theorem crossingQuantile_zero_band {d : ℕ} (hd : 3 ≤ d) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) (ξ : ℝ)
    {Y : ℕ → Space d → Ω → ℝ}
    (hY : HigherDimLFPP.IsBandVersion P W K.1 1 1 (Y 0))
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : crossingQuantile P ξ Y q 0 = 1 := by
  haveI : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have he := crossingDistance_zero_band_ae hd hW K ξ hY
  have hbad : P {ω | crossingDistance ξ Y 0 ω < 1 ∨ 1 < crossingDistance ξ Y 0 ω} = 0 := by
    apply measure_mono_null (t := {ω | crossingDistance ξ Y 0 ω ≠ 1})
    · intro ω hω h
      simp only [mem_setOf_eq] at hω
      rw [h] at hω
      exact hω.elim (lt_irrefl _) (lt_irrefl _)
    · exact ae_iff.mp he
  have hh := Crude.lowerQuantile_mem_Icc_of_measure_le
    (measurable_crossingDistance ξ Y 0 hY.continuous hY.measurable).aemeasurable
    (p := ENNReal.ofReal q) (δ := 0) (ENNReal.ofReal_pos.mpr hq0)
    (ENNReal.ofReal_lt_one.mpr hq1) (ENNReal.ofReal_pos.mpr hq0) bot_le
    (le_of_eq hbad)
  exact le_antisymm hh.2 hh.1

theorem crossingLogMedian_zero_band {d : ℕ} (hd : 3 ≤ d) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) (ξ : ℝ)
    {Y : ℕ → Space d → Ω → ℝ}
    (hY : HigherDimLFPP.IsBandVersion P W K.1 1 1 (Y 0)) :
    crossingLogMedian P ξ Y 0 = 0 := by
  rw [crossingLogMedian, crossingMedian,
    crossingQuantile_zero_band hd hW K ξ hY (by norm_num) (by norm_num), Real.log_one]

/-- Recentring a Gaussian tail costs only a fixed prefactor. This local helper
is used for the lower median rather than assuming a median-centered inequality. -/
theorem gaussian_tail_recenter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} {μ c σ K : ℝ} (hσ : 0 < σ) (_hK : 0 ≤ K)
    (hshift : |c - μ| ≤ K * σ)
    (htail : ∀ t : ℝ, 0 ≤ t → P {ω | t ≤ |Z ω - μ|} ≤
      ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * σ ^ 2))))
    {t : ℝ} (ht : 0 ≤ t) :
    P {ω | t < |Z ω - c|} ≤
      ENNReal.ofReal ((2 * Real.exp (K ^ 2 / 2)) * Real.exp (-t ^ 2 / (8 * σ ^ 2))) := by
  have hpre : 2 ≤ 2 * Real.exp (K ^ 2 / 2) := by
    have := Real.one_le_exp (show 0 ≤ K ^ 2 / 2 by positivity)
    linarith
  by_cases hlarge : 2 * K * σ ≤ t
  · have hsub : {ω | t < |Z ω - c|} ⊆ {ω | t / 2 ≤ |Z ω - μ|} := by
      intro ω hω
      have hh := abs_sub_le (Z ω) μ c
      rw [abs_sub_comm μ c] at hh
      change t < |Z ω - c| at hω
      change t / 2 ≤ |Z ω - μ|
      nlinarith
    have he : -(t / 2) ^ 2 / (2 * σ ^ 2) = -t ^ 2 / (8 * σ ^ 2) := by ring
    exact (measure_mono hsub).trans ((htail (t / 2) (by positivity)).trans
      (ENNReal.ofReal_le_ofReal (by rw [he]; exact mul_le_mul_of_nonneg_right hpre (Real.exp_pos _).le)))
  · have ht' : t ≤ 2 * K * σ := (lt_of_not_ge hlarge).le
    have hsquare : t ^ 2 ≤ (2 * K * σ) ^ 2 := pow_le_pow_left₀ ht ht' 2
    have hfrac : t ^ 2 / (8 * σ ^ 2) ≤ K ^ 2 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hexp : 1 ≤ Real.exp (K ^ 2 / 2 - t ^ 2 / (8 * σ ^ 2)) :=
      Real.one_le_exp (sub_nonneg.mpr hfrac)
    have hb : 1 ≤ (2 * Real.exp (K ^ 2 / 2)) * Real.exp (-t ^ 2 / (8 * σ ^ 2)) := by
      rw [sub_eq_add_neg, Real.exp_add] at hexp
      rw [neg_div]
      nlinarith
    exact prob_le_one.trans (by simpa using ENNReal.ofReal_le_ofReal hb)

/-- Sharp-band crossing logs are integrable, including a zero-width band. -/
theorem integrable_log_crossingDistance {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) (ξ : ℝ) {Y : ℕ → Space d → Ω → ℝ} (n : ℕ)
    (hY : HigherDimLFPP.IsBandVersion P W K.1 ((2 : ℝ) ^ n)⁻¹ 1 (Y n)) :
    Integrable (fun ω => Real.log (crossingDistance ξ Y n ω)) P :=
  integrable_log_acrossDist K.2 hW (by positivity) hY ξ 0 (by norm_num)

/-- The fixed-quantile/mean window used in SV-04.3, for nonzero sharp depth. -/
theorem crossingQuantile_mean_window {d : ℕ} (hd : 3 ≤ d) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ)
    {Y : ℕ → Space d → Ω → ℝ} {n : ℕ} (hn : 0 < n)
    (hY : HigherDimLFPP.IsBandVersion P W K.1 ((2 : ℝ) ^ n)⁻¹ 1 (Y n))
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    |Real.log (crossingQuantile P ξ Y q n) - ∫ ω, Real.log (crossingDistance ξ Y n ω) ∂P| ≤
      quantileConst q * ξ * Real.sqrt ((n : ℝ) * Real.log 2) := by
  have ha : ((2 : ℝ) ^ n)⁻¹ < 1 := by
    rw [inv_lt_one₀ (by positivity)]
    exact one_lt_pow₀ one_lt_two (by omega)
  have hh := abs_log_lowerQuantile_sub_integral_le_of_logLipschitz K.2 hW
    (by positivity) ha hY (isCompact_cbox (0 : Space d) 2) hξ.ne'
    (isSupLipschitzOn_log_acrossDist ξ (0 : Space d) (by norm_num : (1 : ℝ) < 2))
    (fun φ hφ => acrossDist_pos (by omega) hφ (by norm_num) (by norm_num))
    (ENNReal.ofReal_pos.mpr hq0) (ENNReal.ofReal_lt_one.mpr hq1)
  change |Real.log (LQGMetric.lowerQuantile
    (P.map (fun ω => acrossDist ξ (fun z => Y n z ω) 0 2 1)) (ENNReal.ofReal q)) -
      ∫ ω, Real.log (acrossDist ξ (fun z => Y n z ω) 0 2 1) ∂P| ≤ _
  simpa only [ENNReal.toReal_ofReal hq0.le, abs_of_pos hξ, one_div, inv_inv, Real.log_pow] using hh

/-- Fixed lower crossing quantiles differ on the `sqrt n` scale; no distance
exponent or high-quantile limit is a premise. -/
theorem crossingQuantile_levels {d : ℕ} (hd : 3 ≤ d) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ)
    {Y : ℕ → Space d → Ω → ℝ} {n : ℕ} (hn : 0 < n)
    (hY : HigherDimLFPP.IsBandVersion P W K.1 ((2 : ℝ) ^ n)⁻¹ 1 (Y n))
    {q u : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hu0 : 0 < u) (hu1 : u < 1) :
    |Real.log (crossingQuantile P ξ Y q n) - Real.log (crossingQuantile P ξ Y u n)| ≤
      (quantileConst q + quantileConst u) * ξ * Real.sqrt ((n : ℝ) * Real.log 2) := by
  have hq := crossingQuantile_mean_window hd hW K hξ hn hY hq0 hq1
  have hu := crossingQuantile_mean_window hd hW K hξ hn hY hu0 hu1
  have hh := abs_sub_le (Real.log (crossingQuantile P ξ Y q n))
    (∫ ω, Real.log (crossingDistance ξ Y n ω) ∂P) (Real.log (crossingQuantile P ξ Y u n))
  rw [abs_sub_comm (∫ ω, Real.log (crossingDistance ξ Y n ω) ∂P)] at hh
  nlinarith

/-- Median-centered (4.4) for the sharp reference crossing at every positive
integer depth. The constant is chosen before the cutoff and tail threshold. -/
theorem log_crossing_median_tail_pos {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d)
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : WhiteNoiseIndex d → Ω → ℝ}, IsWhiteNoise P W →
      ∀ Y : ℕ → Space d → Ω → ℝ, ∀ n : ℕ, 0 < n →
      HigherDimLFPP.IsBandVersion P W K.1 ((2 : ℝ) ^ n)⁻¹ 1 (Y n) →
      ∀ t : ℝ, 0 ≤ t →
      P {ω | t < |Real.log (crossingDistance ξ Y n ω) - crossingLogMedian P ξ Y n|} ≤
        ENNReal.ofReal (C * Real.exp (-t ^ 2 / (C * ((n : ℝ) + 1)))) := by
  let K₀ := quantileConst (1 / 2)
  let B := 2 * Real.exp (K₀ ^ 2 / 2)
  let C := max B (8 * ξ ^ 2 * Real.log 2)
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := lt_of_lt_of_le hB (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro Ω _ P W hW Y n hn hY t ht
  haveI : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let σ := ξ * Real.sqrt ((n : ℝ) * Real.log 2)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hσsq : σ ^ 2 = ξ ^ 2 * ((n : ℝ) * Real.log 2) := by
    dsimp only [σ]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hshift := crossingQuantile_mean_window hd hW K hξ hn hY
    (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hshift' : |crossingLogMedian P ξ Y n - ∫ ω, Real.log (crossingDistance ξ Y n ω) ∂P| ≤
      K₀ * σ := by simpa only [crossingLogMedian, crossingMedian, σ, K₀, mul_assoc] using hshift
  have htail : ∀ u : ℝ, 0 ≤ u → P {ω | u ≤
      |Real.log (crossingDistance ξ Y n ω) - ∫ ω, Real.log (crossingDistance ξ Y n ω) ∂P|} ≤
      ENNReal.ofReal (2 * Real.exp (-u ^ 2 / (2 * σ ^ 2))) := by
    intro u hu
    have hh := measure_abs_log_acrossDist_sub_ge_le K.2 hW (by positivity)
      (show ((2 : ℝ) ^ n)⁻¹ ≤ 1 from inv_le_one₀ (by positivity) |>.mpr
        (one_le_pow₀ (by norm_num))) hY ξ (0 : Space d) (by norm_num : (1 : ℝ) < 2) hu
    simpa only [crossingDistance, one_div, inv_inv, Real.log_pow, hσsq, mul_assoc] using hh
  have hh := gaussian_tail_recenter hσ (quantileConst_nonneg (1 / 2)) hshift' htail ht
  refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
  have hden : 8 * σ ^ 2 ≤ C * ((n : ℝ) + 1) := by
    have hbase : 8 * ξ ^ 2 * Real.log 2 ≤ C := le_max_right _ _
    rw [hσsq]
    nlinarith [mul_le_mul_of_nonneg_right hbase hn0.le]
  have hexp : Real.exp (-t ^ 2 / (8 * σ ^ 2)) ≤
      Real.exp (-t ^ 2 / (C * ((n : ℝ) + 1))) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) hden
  exact mul_le_mul (le_max_left _ _) hexp (Real.exp_pos _).le hC.le

/-- The source median-centered crossing concentration (4.4), now including
depth zero, with a constant uniform in every nonnegative integer cutoff. -/
theorem log_crossing_median_tail {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d)
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : WhiteNoiseIndex d → Ω → ℝ}, IsWhiteNoise P W →
      ∀ Y : ℕ → Space d → Ω → ℝ,
      (∀ n : ℕ, HigherDimLFPP.IsBandVersion P W K.1 ((2 : ℝ) ^ n)⁻¹ 1 (Y n)) →
      ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t →
      P {ω | t < |Real.log (crossingDistance ξ Y n ω) - crossingLogMedian P ξ Y n|} ≤
        ENNReal.ofReal (C * Real.exp (-t ^ 2 / (C * ((n : ℝ) + 1)))) := by
  obtain ⟨C, hC, htail⟩ := log_crossing_median_tail_pos hd K hξ
  refine ⟨C, hC, ?_⟩
  intro Ω _ P W hW Y hY n t ht
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hY0 : IsBandVersion P W K.1 1 1 (Y 0) := by simpa using hY 0
    have hD := crossingDistance_zero_band_ae hd hW K ξ hY0
    have hm := crossingLogMedian_zero_band hd hW K ξ hY0
    have he : P {ω | t < |Real.log (crossingDistance ξ Y 0 ω) - crossingLogMedian P ξ Y 0|} = 0 := by
      apply measure_mono_null (t := {ω | crossingDistance ξ Y 0 ω ≠ 1})
      · intro ω hω h
        change t < |Real.log (crossingDistance ξ Y 0 ω) - crossingLogMedian P ξ Y 0| at hω
        rw [h, Real.log_one, hm, sub_self, abs_zero] at hω
        exact (not_lt_of_ge ht) hω
      · exact ae_iff.mp hD
    rw [he]
    exact bot_le
  · exact htail hW Y n hn (hY n) t ht

end PositiveQMetric

#print axioms PositiveQMetric.crossingDistance_characterization
#print axioms PositiveQMetric.measurable_crossingDistance
#print axioms PositiveQMetric.crossingQuantile_pos
#print axioms PositiveQMetric.crossingDistance_zero_band_ae
#print axioms PositiveQMetric.crossingQuantile_zero_band
#print axioms PositiveQMetric.crossingLogMedian_zero_band
#print axioms PositiveQMetric.gaussian_tail_recenter
#print axioms PositiveQMetric.integrable_log_crossingDistance
#print axioms PositiveQMetric.crossingQuantile_mean_window
#print axioms PositiveQMetric.crossingQuantile_levels
#print axioms PositiveQMetric.log_crossing_median_tail_pos
#print axioms PositiveQMetric.log_crossing_median_tail
