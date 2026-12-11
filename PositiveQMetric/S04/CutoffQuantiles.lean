import PositiveQMetric.S04.SharpBands
import PositiveQMetric.S04.CrossingConcentration
import PositiveQMetric.Prelim.E22CutoffTransfer

/-!
# SV-04.4: coupled sharp-cutoff quantiles

Paper Lemma 4.2, (4.5)–(4.6), text lines 919–1002. The generic functional
helper is specialized below to the actual point path distance and reference
crossing. Its Lipschitz and positivity premises are proved deterministic
properties of these functionals, rather than concentration inputs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Real
open HigherDimLFPP HigherDimLFPP.Conc HigherDimLQGMetric.DGZ

namespace PositiveQMetric

/-- Local functional adapter: a compact-sup log-Lipschitz functional of the
sharp field has the short integer-cutoff quantile shift from SV-04.4. -/
theorem sharp_functional_quantile_short_shift {d : ℕ} [NeZero d] (K : NoiseKernel d)
    {V : Set (Space d)} (hV : IsCompact V) {ξ : ℝ} (hξ : 0 < ξ)
    (Φ : (Space d → ℝ) → ℝ)
    (hΦ : IsSupLipschitzOn V |ξ| fun φ => Real.log (Φ φ))
    (hpos : ∀ φ : Space d → ℝ, Continuous φ → 0 < Φ φ)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : WhiteNoiseIndex d → Ω → ℝ}, IsWhiteNoise P W →
      ∀ H : ℕ → Space d → Ω → ℝ, (∀ n : ℕ, IsSharpVersion P W K n (H n)) →
      ∀ j n : ℕ, j < n →
      |Real.log (LQGMetric.lowerQuantile (P.map fun ω => Φ fun z => H n z ω) (ENNReal.ofReal q)) -
        Real.log (LQGMetric.lowerQuantile (P.map fun ω => Φ fun z => H j z ω) (ENNReal.ofReal q))| ≤
        C * Real.sqrt (((n - j : ℕ) : ℝ) * ((n : ℝ) + 1)) := by
  let ε := min q (1 - q) / 8
  have hε : 0 < ε := div_pos (lt_min hq0 (sub_pos.mpr hq1)) (by norm_num)
  have hεq : ε ≤ q / 8 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hεq' : ε ≤ (1 - q) / 8 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  obtain ⟨Cb, hCb, hband⟩ := sharp_cutoff_difference_prob K V hV.isBounded hε
  let F := quantileConst (q / 2) + quantileConst ((1 + q) / 2) + 2 * quantileConst q
  have hF : 0 ≤ F := by
    dsimp [F]
    have := quantileConst_nonneg (q / 2)
    have := quantileConst_nonneg ((1 + q) / 2)
    have := quantileConst_nonneg q
    positivity
  refine ⟨ξ * Cb + ξ * √(Real.log 2) * F, by positivity, ?_⟩
  intro Ω _ P W hW H hH j n hjn
  haveI : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hvers : ∀ k : ℕ, IsBandVersion P W K.1 ((2 : ℝ) ^ k)⁻¹ 1 (H k) := by
    intro k
    simpa only [IsSharpVersion, dyadicScale, NNReal.coe_natCast,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast] using hH k
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  let r := √(((n - j : ℕ) : ℝ) * ((n : ℝ) + 1))
  let M := ξ * (Cb * r)
  let σ := ξ * √((n : ℝ) * Real.log 2)
  let bad := {ω | ∃ z ∈ V, Cb * r < |H n z ω - H j z ω|}
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hM : 0 ≤ M := by dsimp [M, r]; positivity
  have hLip : ∀ φ ψ : Space d → ℝ, Continuous φ → Continuous ψ → ∀ A : ℝ, 0 ≤ A →
      (∀ z ∈ V, |φ z - ψ z| ≤ A) → |Real.log (Φ φ) - Real.log (Φ ψ)| ≤ |ξ| * A := hΦ
  have hm : ∀ k, Measurable fun ω => Φ fun z => H k z ω := fun k =>
    measurable_of_logLipschitz_of_pos (hvers k) hV hLip hpos
  have hlogs : ∀ ω ∉ bad,
      |Real.log (Φ fun z => H j z ω) - Real.log (Φ fun z => H n z ω)| ≤ M := by
    intro ω hω
    have hh := hLip _ _ ((hvers j).continuous ω) ((hvers n).continuous ω)
      (Cb * r) (by dsimp [r]; positivity) (fun z hz => ?_)
    · simpa only [abs_of_pos hξ] using hh
    · rw [abs_sub_comm]
      exact le_of_not_gt fun h => hω ⟨z, hz, h⟩
  have hσsq : σ ^ 2 = ξ ^ 2 * ((n : ℝ) * Real.log 2) := by
    dsimp [σ]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have htail : ∀ t : ℝ, 0 ≤ t → P {ω | t ≤ |Real.log (Φ fun z => H n z ω) -
      ∫ ω, Real.log (Φ fun z => H n z ω) ∂P|} ≤
      ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * σ ^ 2))) := by
    intro t ht
    have hh := measure_abs_log_sub_ge_le_of_logLipschitz K.2 hW (by positivity)
      (inv_le_one₀ (by positivity) |>.mpr (one_le_pow₀ (by norm_num))) (hvers n) hV ξ hLip ht
    simpa only [one_div, inv_inv, Real.log_pow, hσsq, mul_assoc] using hh
  have he := e22_log_quantile_cutoff_transfer (hm j).aemeasurable (hm n).aemeasurable
    (ae_of_all _ fun ω => hpos _ ((hvers j).continuous ω))
    (ae_of_all _ fun ω => hpos _ ((hvers n).continuous ω))
    (hband hW H hH j n hjn) hM
    (fun ω hω => ?_) (fun ω hω => ?_)
    (p := ENNReal.ofReal q) (lo := ENNReal.ofReal (q / 2))
    (hi := ENNReal.ofReal ((1 + q) / 2))
    (ENNReal.ofReal_pos.mpr hq0) (ENNReal.ofReal_lt_one.mpr hq1)
    (ENNReal.ofReal_pos.mpr (by positivity)) (ENNReal.ofReal_lt_one.mpr (by linarith))
    (ENNReal.ofReal_pos.mpr (by linarith)) (ENNReal.ofReal_lt_one.mpr (by linarith))
    (by rw [← ENNReal.ofReal_add hq0.le hε.le]; exact ENNReal.ofReal_le_ofReal (by linarith))
    (by rw [← ENNReal.ofReal_add (by positivity) hε.le];
        exact (ENNReal.ofReal_lt_ofReal_iff hq0).mpr (by linarith))
    hσ htail
  · have hσle : σ ≤ ξ * √(Real.log 2) * r := by
      have hgap : (1 : ℝ) ≤ ((n - j : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - j by omega)
      have hs : √(n : ℝ) ≤ r := Real.sqrt_le_sqrt (by nlinarith)
      dsimp [σ]
      rw [Real.sqrt_mul hn'.le]
      nlinarith [mul_le_mul_of_nonneg_left hs (mul_nonneg hξ.le (Real.sqrt_nonneg (Real.log 2)))]
    have he' : |Real.log (LQGMetric.lowerQuantile (P.map fun ω => Φ fun z => H n z ω) (ENNReal.ofReal q)) -
        Real.log (LQGMetric.lowerQuantile (P.map fun ω => Φ fun z => H j z ω) (ENNReal.ofReal q))| ≤
        M + σ * F := by
      rw [abs_sub_comm]
      simpa only [ENNReal.toReal_ofReal (show 0 ≤ q / 2 by positivity),
        ENNReal.toReal_ofReal (show 0 ≤ (1 + q) / 2 by linarith), ENNReal.toReal_ofReal hq0.le] using he
    exact he'.trans (by dsimp [M]; nlinarith [mul_le_mul_of_nonneg_right hσle hF])
  · have hh := (abs_le.mp (hlogs ω hω)).2
    have he := Real.exp_le_exp.mpr hh
    rw [Real.exp_sub, Real.exp_log (hpos _ ((hvers j).continuous ω)),
      Real.exp_log (hpos _ ((hvers n).continuous ω))] at he
    exact (div_le_iff₀ (hpos _ ((hvers n).continuous ω))).mp he
  · have hh := (abs_le.mp (hlogs ω hω)).1
    have he := Real.exp_le_exp.mpr hh
    rw [Real.exp_sub, Real.exp_log (hpos _ ((hvers j).continuous ω)),
      Real.exp_log (hpos _ ((hvers n).continuous ω))] at he
    exact (le_div_iff₀ (hpos _ ((hvers n).continuous ω))).mp he

/-- SV-04.4, sharp model, any fixed joined point geometry in a bounded
domain. All quantile levels are fixed interior levels, with no exponent limit. -/
theorem sharp_point_quantile_short_shift {d : ℕ} [NeZero d] (K : NoiseKernel d)
    {V U : Set (Space d)} (hV : IsCompact V) (hUV : U ⊆ V)
    {x y : Space d} (hxy : x ≠ y) (hjoin : PcwJoined U x y)
    {ξ : ℝ} (hξ : 0 < ξ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : WhiteNoiseIndex d → Ω → ℝ}, IsWhiteNoise P W →
      ∀ H : ℕ → Space d → Ω → ℝ, (∀ n : ℕ, IsSharpVersion P W K n (H n)) →
      ∀ j n : ℕ, j < n →
      |Real.log (LQGMetric.lowerQuantile (P.map fun ω => lfppDistOn ξ (fun z => H n z ω) U x y)
          (ENNReal.ofReal q)) -
        Real.log (LQGMetric.lowerQuantile (P.map fun ω => lfppDistOn ξ (fun z => H j z ω) U x y)
          (ENNReal.ofReal q))| ≤
        C * Real.sqrt (((n - j : ℕ) : ℝ) * ((n : ℝ) + 1)) :=
  sharp_functional_quantile_short_shift K hV hξ (fun φ => lfppDistOn ξ φ U x y)
    (isSupLipschitzOn_log_lfppDistOn ξ hjoin.mem_left y hUV)
    (fun _ hφ => lfppDistOn_pos hφ hxy hjoin) hq0 hq1

/-- SV-04.4, sharp reference crossing, including the shift from depth zero. -/
theorem sharp_crossing_quantile_short_shift {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d)
    {ξ : ℝ} (hξ : 0 < ξ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : WhiteNoiseIndex d → Ω → ℝ}, IsWhiteNoise P W →
      ∀ H : ℕ → Space d → Ω → ℝ, (∀ n : ℕ, IsSharpVersion P W K n (H n)) →
      ∀ j n : ℕ, j < n →
      |Real.log (crossingQuantile P ξ H q n) - Real.log (crossingQuantile P ξ H q j)| ≤
        C * Real.sqrt (((n - j : ℕ) : ℝ) * ((n : ℝ) + 1)) := by
  haveI : NeZero d := ⟨by omega⟩
  exact sharp_functional_quantile_short_shift K (isCompact_cbox (0 : Space d) 2) hξ
    (fun φ => acrossDist ξ φ 0 2 1)
    (isSupLipschitzOn_log_acrossDist ξ (0 : Space d) (by norm_num : (1 : ℝ) < 2))
    (fun _ hφ => acrossDist_pos (by omega) hφ (by norm_num) (by norm_num)) hq0 hq1

/-- The sharp crossing log medians have the exact linear bound in (4.5).
This follows from the proved short shift and the proved value `a₀=0`. -/
theorem sharp_crossing_log_median_linear {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d)
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : WhiteNoiseIndex d → Ω → ℝ}, IsWhiteNoise P W →
      ∀ H : ℕ → Space d → Ω → ℝ, (∀ n : ℕ, IsSharpVersion P W K n (H n)) →
      ∀ n : ℕ, |crossingLogMedian P ξ H n| ≤ C * n := by
  obtain ⟨C, hC, hshift⟩ := sharp_crossing_quantile_short_shift hd K hξ
    (q := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨2 * C, by positivity, ?_⟩
  intro Ω _ P W hW H hH n
  have hzero : crossingLogMedian P ξ H 0 = 0 :=
    crossingLogMedian_zero_band hd hW K ξ (by
      simpa [IsSharpVersion, dyadicScale] using hH 0)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [hzero, abs_zero, Nat.cast_zero, mul_zero, le_refl]
  · have hh := hshift hW H hH 0 n hn
    change |crossingLogMedian P ξ H n - crossingLogMedian P ξ H 0| ≤ _ at hh
    rw [hzero, sub_zero, Nat.sub_zero] at hh
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hs : Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) ≤ 2 * n := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left hs hC.le])

end PositiveQMetric

#print axioms PositiveQMetric.sharp_functional_quantile_short_shift
#print axioms PositiveQMetric.sharp_point_quantile_short_shift
#print axioms PositiveQMetric.sharp_crossing_quantile_short_shift
#print axioms PositiveQMetric.sharp_crossing_log_median_linear
