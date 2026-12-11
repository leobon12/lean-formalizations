import PositiveQMetric.S07.LowerCrossing
import PositiveQMetric.S03.Summability
import HigherDimLQGMetric.DGZ.ConcentrationQuantile
import SupercriticalLQGUniqueness.B2.QPos.Asymptotic

/-!
# SV-07.4: the uniform large-gap lower quantile comparison

Paper Lemma 7.1 and (7.2), text lines 1512–1538 (PDF pp. 28–29).
The proof retains strict lower-tail events throughout: a probability bound
below the quantile level forces the lower quantile above the threshold,
including laws with atoms. Polynomial geometry losses are absorbed before
choosing the cutoff, and the cutoff is independent of the fine depth.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open HigherDimLFPP HigherDimLFPP.Conc HigherDimLQGMetric.DGZ
open scoped ENNReal NNReal

namespace PositiveQMetric
namespace S07

variable {d : ℕ} {Ω : Type}

/-- Atom-safe lower-quantile comparison. Only the strict lower tail at the
threshold is bounded; no assertion of atomlessness is needed. -/
theorem threshold_le_lowerQuantile [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z)
    {p : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p < 1) {a : ℝ}
    (htail : P {ω | Z ω < a} < p) : a ≤ LQGMetric.lowerQuantile (P.map Z) p := by
  by_contra h
  have hq : LQGMetric.lowerQuantile (P.map Z) p < a := lt_of_not_ge h
  have hmass := (LQGMetric.isQuantile_lowerQuantile (μ := P.map Z) hp0 hp1).1
  rw [Measure.map_apply hZ measurableSet_Iic] at hmass
  have hsub : Z ⁻¹' Iic (LQGMetric.lowerQuantile (P.map Z) p) ⊆ {ω | Z ω < a} :=
    fun ω hω => lt_of_le_of_lt hω hq
  exact (not_lt.mpr (hmass.trans (measure_mono hsub))) htail

/-- R8 specialized to the actual wide reference shell; its constant is
independent of the cutoff, and the source field version is explicit. -/
lemma sharp_shell_quantile_mean_window [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) (hd : 0 < d) {ξ R : ℝ} (hξ : 0 < ξ) (hR : 0 < R)
    {H : ℕ → Space d → Ω → ℝ} {n : ℕ} (hn : 0 < n)
    (hH : IsBandVersion P W K.1 ((2 : ℝ)^n)⁻¹ 1 (H n))
    {p : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p < 1) :
    |Real.log (LQGMetric.lowerQuantile (P.map (fun ω => shellCrossing ξ R (H n · ω))) p) -
      ∫ ω, Real.log (shellCrossing ξ R (H n · ω)) ∂P| ≤
        quantileConst p.toReal * ξ * Real.sqrt (Real.log 2) * Real.sqrt n := by
  have hlt : ((2 : ℝ)^n)⁻¹ < 1 := by
    rw [inv_lt_one₀ (by positivity)]
    exact one_lt_pow₀ one_lt_two (by omega)
  have h := abs_log_lowerQuantile_sub_integral_le_of_logLipschitz K.2 hW
    (by positivity) hlt hH (isCompact_cbox (0 : Space d) (2*R)) hξ.ne'
    (isSupLipschitzOn_log_acrossDist ξ (0 : Space d) (by linarith : R < 2*R))
    (fun φ hφ => acrossDist_pos hd hφ hR.le (by linarith)) hp0 hp1
  simpa only [shellCrossing, one_div, inv_inv, Real.log_pow,
    Real.sqrt_mul (Nat.cast_nonneg n), abs_of_pos hξ, mul_comm, mul_left_comm, mul_assoc] using h

/-- The sharp crossing logarithm's mean has the same rate as its lower
fixed quantile. This uses the already proved Gaussian quantile window. -/
lemma sharp_shell_mean_log_rate [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) (hd : 0 < d) {ξ R χ : ℝ} (hξ : 0 < ξ) (hR : 0 < R)
    {H : ℕ → Space d → Ω → ℝ}
    (hH : ∀ n, IsBandVersion P W K.1 ((2 : ℝ)^n)⁻¹ 1 (H n))
    {p : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p < 1)
    (hrate : S04AnnularQuantileRateInput P H ξ R χ p) :
    Tendsto (fun n : ℕ => (∫ ω, Real.log (shellCrossing ξ R (H n · ω)) ∂P)/(n : ℝ))
      atTop (nhds (-χ*Real.log 2)) := by
  let q : ℕ → ℝ := fun n => LQGMetric.lowerQuantile
    (P.map (fun ω => shellCrossing ξ R (H n · ω))) p
  let μ : ℕ → ℝ := fun n => ∫ ω, Real.log (shellCrossing ξ R (H n · ω)) ∂P
  let C := quantileConst p.toReal*ξ*Real.sqrt (Real.log 2)
  have hzero : Tendsto (fun n : ℕ => (μ n-Real.log (q n))/(n : ℝ)) atTop (nhds 0) := by
    apply squeeze_zero_norm' (a := fun n : ℕ => C*(Real.sqrt (n : ℝ)/(n : ℝ)))
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hh := sharp_shell_quantile_mean_window hW K hd hξ hR (by omega) (hH n) hp0 hp1
      rw [abs_sub_comm] at hh
      simpa only [q, μ, C, Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), mul_div_assoc]
        using div_le_div_of_nonneg_right hh (Nat.cast_nonneg n)
    · simpa only [mul_zero] using
        SupercriticalLQGUniqueness.B2.QPos.sqrt_nat_div_nat_tendsto_zero.const_mul C
  have h := hrate.add hzero
  simp only [add_zero] at h
  convert h using 1
  ext n
  dsimp [S04AnnularQuantileRateInput, q, μ, shellCrossing]
  ring

/-- Proposition 4.4 and R8 give a sharp-shell strict lower-tail bound
which tends to zero. This is the probabilistic ingredient of SV-07.4. -/
theorem sharp_shell_lower_tail [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) (hd : 0 < d) {ξ R χ : ℝ} (hξ : 0 < ξ) (hR : 0 < R)
    {H : ℕ → Space d → Ω → ℝ}
    (hH : ∀ n, IsBandVersion P W K.1 ((2 : ℝ)^n)⁻¹ 1 (H n))
    {p : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p < 1)
    (hrate : S04AnnularQuantileRateInput P H ξ R χ p)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (err : ℕ → ℝ) (M : ℕ), Tendsto err atTop (nhds 0) ∧
      (∀ n, 0 ≤ err n) ∧ ∀ n : ℕ, M ≤ n →
      P {ω | shellCrossing ξ R (H n · ω) < (2 : ℝ)^(-(χ+δ)*(n : ℝ))} ≤
        ENNReal.ofReal (err n) := by
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let β := δ*Real.log 2/2
  have hβ : 0 < β := by dsimp [β]; positivity
  have hmean := sharp_shell_mean_log_rate hW K hd hξ hR hH hp0 hp1 hrate
  have hbelow : ∀ᶠ n : ℕ in atTop,
      -(χ+δ/2)*Real.log 2 <
        (∫ ω, Real.log (shellCrossing ξ R (H n · ω)) ∂P)/(n : ℝ) :=
    hmean.eventually (lt_mem_nhds (by nlinarith : -(χ+δ/2)*Real.log 2 < -χ*Real.log 2))
  obtain ⟨M, hM⟩ := eventually_atTop.mp hbelow
  let γ := β^2/(2*ξ^2*Real.log 2)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  refine ⟨fun n => 2*Real.exp (-γ*(n : ℝ)), max 1 M, ?_,
    (fun n => by positivity), fun n hn => ?_⟩
  · simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hγ)).const_mul 2
  · have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hm := hM n ((le_max_right _ _).trans hn)
    rw [lt_div_iff₀ hn0] at hm
    have htail := measure_abs_log_acrossDist_sub_ge_le K.2 hW (by positivity)
      (by exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))) (hH n) ξ 0
      (by linarith : R < 2*R) (t := β*n) (by positivity)
    have hsub : {ω | shellCrossing ξ R (H n · ω) < (2 : ℝ)^(-(χ+δ)*(n : ℝ))} ⊆
        {ω | β*n ≤ |Real.log (shellCrossing ξ R (H n · ω)) -
          ∫ ω', Real.log (shellCrossing ξ R (H n · ω')) ∂P|} := by
      intro ω hω
      have hpos := acrossDist_pos (ξ := ξ) (c := (0 : Space d)) hd ((hH n).continuous ω) hR.le (by linarith : R < 2*R)
      have hl := Real.log_lt_log hpos hω
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hl
      change Real.log (shellCrossing ξ R (H n · ω)) < -(χ+δ)*(n : ℝ)*Real.log 2 at hl
      have hab := le_abs_self (Real.log (shellCrossing ξ R (H n · ω)) -
        ∫ ω', Real.log (shellCrossing ξ R (H n · ω')) ∂P)
      have hab' := neg_le_abs (Real.log (shellCrossing ξ R (H n · ω)) -
        ∫ ω', Real.log (shellCrossing ξ R (H n · ω')) ∂P)
      dsimp [β]
      nlinarith
    refine (measure_mono hsub).trans (htail.trans (ENNReal.ofReal_le_ofReal ?_))
    apply le_of_eq
    congr 2
    rw [one_div, inv_inv, Real.log_pow]
    dsimp [γ]
    field_simp <;> ring

/-- Fixed polynomial component losses are negligible at every positive
exponential rate, with no sign condition on the crossing exponent χ. -/
lemma largeGap_polynomial_subexp (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m : ℕ => C*((largeGapClusterSize d m : ℝ)+1)*
      (2 : ℝ)^(-ε*(m : ℝ))) atTop (nhds 0) := by
  have hp := (summable_surface_connection (ξ := 1) (Q := ε) (a := 0)
    (k := ((2*d : ℕ) : ℝ)) (by norm_num) hε (by positivity)).tendsto_atTop_zero
  have hg := (summable_surface_connection (ξ := 1) (Q := ε) (a := 0)
    (k := 0) (by norm_num) hε le_rfl).tendsto_atTop_zero
  simp only [one_mul, sub_zero, Real.rpow_zero, one_mul] at hg hp
  have h := (hp.const_mul ((3 : ℝ)^d)).add hg
  have h' := h.const_mul C
  simp only [mul_zero, add_zero, Real.rpow_natCast] at h'
  convert h' using 1
  ext m
  simp only [largeGapClusterSize, Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
    Nat.cast_one, Nat.cast_ofNat, Real.rpow_natCast]
  rw [add_comm (m : ℝ) 1]
  ring

lemma eventually_largeGap_geometry {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      6*((largeGapClusterSize d m : ℝ)+1)*(R*rscale m) < R ∧
      12*Real.sqrt d*R*((largeGapClusterSize d m : ℝ)+1) ≤
        (2 : ℝ)^(ε*(m : ℝ)) := by
  have hmesh := (largeGap_polynomial_subexp (d := d) (6*R) (ε := 1) (by norm_num)).eventually
    (gt_mem_nhds hR)
  have hpoly := (largeGap_polynomial_subexp (d := d) (12*Real.sqrt d*R) hε).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hmesh, hpoly] with m hm hp
  constructor
  · have he : 6*((largeGapClusterSize d m : ℝ)+1)*(R*rscale m) =
        (6*R)*((largeGapClusterSize d m : ℝ)+1)*(2 : ℝ)^(-(1 : ℝ)*(m : ℝ)) := by
      rw [show -(1 : ℝ)*(m : ℝ) = -(m : ℝ) by ring, ← inv_two_pow_eq_rpow]
      dsimp [rscale]
      ring
    rw [he]
    exact hm
  · have hp' := hp.le
    rw [show -ε*(m : ℝ) = -(ε*m) by ring, Real.rpow_neg (by norm_num),
      ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) (ε*m)), one_mul] at hp'
    exact hp'

private lemma absorb_crossing_losses {ξ δ χ a denom coarse : ℝ} {m : ℕ}
    (hξ : 0 < ξ) (hδ : 0 < δ) (ha : 0 ≤ a) (hdenom : 0 < denom)
    (hden : denom ≤ (2 : ℝ)^(δ/3*(m : ℝ)))
    (hcoarse : (2 : ℝ)^(-(χ+δ/3)*(m : ℝ)) ≤ coarse) :
    a*(2 : ℝ)^(-(χ+δ)*(m : ℝ)) ≤
      a/denom * Real.exp (-3*ξ*(δ*Real.log 2/(9*ξ))*(m : ℝ))*coarse := by
  have hexp : Real.exp (-3*ξ*(δ*Real.log 2/(9*ξ))*(m : ℝ)) =
      (2 : ℝ)^(-δ/3*(m : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    field_simp <;> ring
  rw [hexp]
  have htwo : (0 : ℝ) < 2 := by norm_num
  calc
    a*(2 : ℝ)^(-(χ+δ)*(m : ℝ)) =
        a/(2 : ℝ)^(δ/3*(m : ℝ))*(2 : ℝ)^(-δ/3*(m : ℝ))*
          (2 : ℝ)^(-(χ+δ/3)*(m : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg htwo.le, mul_assoc a,
        ← Real.rpow_add htwo, mul_assoc a, ← Real.rpow_add htwo]
      congr 2
      ring
    _ ≤ _ := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left ha hdenom hden)
          (Real.rpow_pos_of_pos htwo _).le
      · exact hcoarse
      · exact (Real.rpow_pos_of_pos htwo _).le
      · positivity

/-- SV-07.4, the full uniform-in-s large-gap comparison (7.2), for the
stationary convolution model. Every probability input is an exact earlier
section statement; the fine-shell event and annular adapter are proved in
this packet. No own-step conclusion is included among the hypotheses. -/
theorem crossing_quantile_large_gap [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) (hd : 0 < d)
    {ρ : Mollifier d} {H X : ℝ≥0 → Ω → C(Space d, ℝ)}
    {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F) {RK Rρ : ℝ}
    (hRestrict : FineRestrictionInput P W F RK Rρ) (hRK : 0 ≤ RK) (hRρ : 0 < Rρ)
    (hSupport : ∀ z, Rρ ≤ ‖z‖ → ρ.1 z = 0)
    (hOscInput : E21PolynomialOscillationInput P (fun n x ω => H n ω x))
    (hErase : S04WeightedErasureInput d)
    {ξ R χ : ℝ} (hξ : 0 < ξ) (hR : 0 < R)
    (hSharp : ∀ n : ℕ, IsBandVersion P W K.1 ((2 : ℝ)^n)⁻¹ 1 (fun x ω => H n ω x))
    {p θ : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p ≤ θ^((⌈2*(5*R+RK+Rρ)/R⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hXm : ∀ n : ℕ, ∀ x, Measurable (fun ω => X n ω x))
    (hFm : ∀ p : CutoffPair, ∀ x, Measurable (fun ω => F p ω x))
    (hrate : S04AnnularQuantileRateInput P (fun n x ω => H n ω x) ξ R χ p)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ s m : ℕ, M ≤ m →
      LQGMetric.lowerQuantile (P.map (fun ω => shellCrossing ξ R (X s ω))) p *
        (2 : ℝ)^(-(χ+δ)*(m : ℝ)) ≤
      LQGMetric.lowerQuantile (P.map (fun ω => shellCrossing ξ R (X ((s+m : ℕ) : ℝ≥0) ω))) p := by
  let c : ℕ → ℝ := fun n => LQGMetric.lowerQuantile
    (P.map (fun ω => shellCrossing ξ R (X n ω))) p
  have hc : ∀ n, 0 < c n := fun n => lowerQuantile_map_pos
    (measurable_acrossDist (fun ω => (X n ω).continuous) (hXm n) ξ 0 (2*R) R).aemeasurable
    (ae_of_all _ fun ω => acrossDist_pos hd (X n ω).continuous hR.le (by linarith)) hp0 hp1
  let t : ℝ := δ*Real.log 2/(9*ξ)
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨errG, mG, herrG, hG⟩ := largeGap_good_event hW h210 hRestrict hRK hRρ
    hSupport hOscInput ξ hR hp0 hp1 hθ1 hpSmall hθ hXm hFm ht
  obtain ⟨errS, mS, herrS, herrSnon, hS⟩ := sharp_shell_lower_tail hW K hd hξ hR hSharp
    hp0 hp1 hrate (δ := δ/3) (by positivity)
  have hpReal : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' (ne_of_lt (hp1.trans ENNReal.one_lt_top))
  have herr : ∀ᶠ m : ℕ in atTop, errG m+errS m < p.toReal :=
    (herrG.add herrS).eventually (gt_mem_nhds (by simpa using hpReal))
  have hgeom := eventually_largeGap_geometry (d := d) hR (show 0 < δ/3 by positivity)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (herr.and hgeom)
  refine ⟨max M (max mG mS), fun s m hm => ?_⟩
  have hmM : M ≤ m := (le_max_left _ _).trans hm
  have hmG : mG ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hmS : mS ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  obtain ⟨E, hEm, hEprob, hEgood⟩ := hG s m hmG
  have hnum := (hM m hmM).1
  obtain ⟨hmesh, hpoly⟩ := (hM m hmM).2
  apply threshold_le_lowerQuantile P
    (measurable_acrossDist (fun ω => (X ((s+m : ℕ) : ℝ≥0) ω).continuous) (hXm (s+m)) ξ 0 (2*R) R) hp0 hp1
  have hsub : {ω | shellCrossing ξ R (X ((s+m : ℕ) : ℝ≥0) ω) <
        c s*(2 : ℝ)^(-(χ+δ)*(m : ℝ))} ⊆ Eᶜ ∪
      {ω | shellCrossing ξ R (H m ω) < (2 : ℝ)^(-(χ+δ/3)*(m : ℝ))} := by
    intro ω hω
    by_cases he : ω ∈ E
    · right
      by_contra hcoarse
      have hlow := crossing_lower_of_shellLabels hErase hd hξ hR hc ht.le (hEgood ω he) hmesh
      have hden : 0 < 12*Real.sqrt d*R*((largeGapClusterSize d m : ℝ)+1) := by
        have hd' : (0 : ℝ) < d := by exact_mod_cast hd
        positivity
      have harith := absorb_crossing_losses hξ hδ (hc s).le hden hpoly (le_of_not_gt hcoarse)
      exact (not_lt.mpr (harith.trans hlow)) hω
    · exact Or.inl he
  have hPE : P Eᶜ ≤ ENNReal.ofReal (errG m) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P Eᶜ)]
    exact ENNReal.ofReal_le_ofReal hEprob
  have hsum : ENNReal.ofReal (errG m)+ENNReal.ofReal (errS m) < p := by
    have hGnon : 0 ≤ errG m := (measureReal_nonneg).trans hEprob
    have hSnon : 0 ≤ errS m := herrSnon m
    rw [← ENNReal.ofReal_add hGnon hSnon, ← ENNReal.ofReal_toReal (ne_of_lt (hp1.trans ENNReal.one_lt_top))]
    exact ENNReal.ofReal_lt_ofReal_iff hpReal |>.mpr hnum
  exact ((measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add hPE (hS m hmS)))).trans_lt hsum

/-- SV-07.4 for the actual sharp model. Unlike the convolution theorem,
this uses only the sharp-band realization and its exact subtraction split. -/
theorem sharp_crossing_quantile_large_gap [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (K : NoiseKernel d) (hd : 0 < d) {H : ℕ → Space d → Ω → ℝ}
    (hH : IsDyadicRealization K.1 P W H)
    {RK : ℝ} (hRK : ∀ x, RK ≤ ‖x‖ → K.1 x = 0)
    (hOscInput : E21PolynomialOscillationInput P H) (hErase : S04WeightedErasureInput d)
    {ξ R χ : ℝ} (hξ : 0 < ξ) (hR : 1 ≤ R)
    {p θ : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p ≤ θ^((⌈2*(5+RK)⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hrate : S04AnnularQuantileRateInput P H ξ R χ p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ s m : ℕ, M ≤ m →
      LQGMetric.lowerQuantile (P.map (fun ω => shellCrossing ξ R (H s · ω))) p *
        (2 : ℝ)^(-(χ+δ)*(m : ℝ)) ≤
      LQGMetric.lowerQuantile (P.map (fun ω => shellCrossing ξ R (H (s+m) · ω))) p := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  let c : ℕ → ℝ := fun n => LQGMetric.lowerQuantile
    (P.map (fun ω => shellCrossing ξ R (H n · ω))) p
  have hc : ∀ n, 0 < c n := fun n => lowerQuantile_map_pos
    (measurable_acrossDist (hH.band n).continuous (hH.band n).measurable ξ 0 (2*R) R).aemeasurable
    (ae_of_all _ fun ω => acrossDist_pos hd ((hH.band n).continuous ω) hRpos.le (by linarith)) hp0 hp1
  let t : ℝ := δ*Real.log 2/(9*ξ)
  have ht : 0 < t := by dsimp [t]; positivity
  have hSharp : ∀ n, IsBandVersion P W K.1 ((2 : ℝ)^n)⁻¹ 1 (H n) := fun n => by
    simpa only [inv_pow] using hH.band n
  obtain ⟨errG, mG, herrG, hG⟩ := sharp_largeGap_good_event K hH hRK hOscInput ξ hR
    hp0 hp1 hθ1 hpSmall hθ ht
  obtain ⟨errS, mS, herrS, herrSnon, hS⟩ := sharp_shell_lower_tail hH.whiteNoise K hd hξ hRpos
    hSharp hp0 hp1 hrate (δ := δ/3) (by positivity)
  have hpReal : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' (ne_of_lt (hp1.trans ENNReal.one_lt_top))
  have herr : ∀ᶠ m : ℕ in atTop, errG m+errS m < p.toReal :=
    (herrG.add herrS).eventually (gt_mem_nhds (by simpa using hpReal))
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (herr.and (eventually_largeGap_geometry (d := d) hRpos (show 0 < δ/3 by positivity)))
  refine ⟨max M (max mG mS), fun s m hm => ?_⟩
  have hmM : M ≤ m := (le_max_left _ _).trans hm
  have hmG : mG ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hmS : mS ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  obtain ⟨E, hEm, hEprob, hEgood⟩ := hG s m hmG
  have hnum := (hM m hmM).1
  obtain ⟨hmesh, hpoly⟩ := (hM m hmM).2
  apply threshold_le_lowerQuantile P
    (measurable_acrossDist (hH.band (s+m)).continuous (hH.band (s+m)).measurable ξ 0 (2*R) R) hp0 hp1
  have hsub : {ω | shellCrossing ξ R (H (s+m) · ω) < c s*(2 : ℝ)^(-(χ+δ)*(m : ℝ))} ⊆ Eᶜ ∪
      {ω | shellCrossing ξ R (H m · ω) < (2 : ℝ)^(-(χ+δ/3)*(m : ℝ))} := by
    intro ω hω
    by_cases he : ω ∈ E
    · right
      by_contra hcoarse
      have hlow := sharp_crossing_lower_of_shellLabels K hH hErase hd hξ hRpos hc ht.le
        (hEgood ω he) hmesh
      have hden : 0 < 12*Real.sqrt d*R*((largeGapClusterSize d m : ℝ)+1) := by
        have hd' : (0 : ℝ) < d := by exact_mod_cast hd
        positivity
      have harith := absorb_crossing_losses hξ hδ (hc s).le hden hpoly (le_of_not_gt hcoarse)
      exact (not_lt.mpr (harith.trans hlow)) hω
    · exact Or.inl he
  have hPE : P Eᶜ ≤ ENNReal.ofReal (errG m) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P Eᶜ)]
    exact ENNReal.ofReal_le_ofReal hEprob
  have hsum : ENNReal.ofReal (errG m)+ENNReal.ofReal (errS m) < p := by
    have hGnon : 0 ≤ errG m := measureReal_nonneg.trans hEprob
    rw [← ENNReal.ofReal_add hGnon (herrSnon m),
      ← ENNReal.ofReal_toReal (ne_of_lt (hp1.trans ENNReal.one_lt_top))]
    exact ENNReal.ofReal_lt_ofReal_iff hpReal |>.mpr hnum
  exact ((measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add hPE (hS m hmS)))).trans_lt hsum

end S07
end PositiveQMetric

#print axioms PositiveQMetric.S07.sharp_shell_lower_tail

#print axioms PositiveQMetric.S07.crossing_quantile_large_gap

#print axioms PositiveQMetric.S07.sharp_crossing_quantile_large_gap
