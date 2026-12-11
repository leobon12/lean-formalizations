import PositiveQMetric.S10.InverseGeneral
import PositiveQMetric.S03.SourceBridge
import PositiveQMetric.Bridges.F0.S03
import PositiveQMetric.Prelim.E21SharpMoment
import PositiveQMetric.Prelim.E21StationaryMomentReal
import PositiveQMetric.Prelim.E21BandMoment

/-!
# §10's field-level inputs for the actual F-0 fields (bridged)

Packet PR-SV-10 (round 2, bridged forms). The §10 inputs of `S10/Inputs.lean` (section
`FieldInputs`) that concern only the Gaussian fields are proved here for the actual fields of
the paper (F-0): the continuous sharp versions `H_t = sourceSharp Hs` (`IsSharpVersion`, the
white-noise integral (2.1) on the band `(2^{-t}, 1)`) and the stationary convolution field
`X_t = sourceStationary ρ Fd = H_{0,∞} * ρ_{2^{-t}}` (`IsFineVersion`), at every real cutoff.

* `s10br_e21RealDepthSupMoment_sharp`: Lemma 2.5(1) at real depth for `H_t`
  (`E21RealDepthSupMomentInput`), from E-21's `sharp_field_exp_sup_abs` at `a = 2^{-t}`.
  (PR-SV-10-B2's `s10b2_e21RealDepthSupMoment_source` proves the same statement; it is not
  imported here because that file had not landed when this one was written.)
* `s10br_e21RealDepthSupMoment_stationary`: the same for `X_t`, from E-21's
  `stationary_field_exp_sup_abs_real` (used for SV-10.12 at bounded cutoffs).
* `s10br_e21RealDepthSupGaussian_sharp`: **`E21RealDepthSupGaussianInput` with no input.**
  Lemma 2.4/2.5 at bounded depth: for `t ≤ 1` the supremum of `|H_t|` over `cbox(0,r)` has the
  Gaussian tail `2e^{M²/2} e^{-x²/4}`. E-21's `band_exp_sup_abs` gives
  `E e^{u sup|H_t|} ≤ 2 exp(uM + u²/2)` with `M` independent of `u` and of `t ≤ 1`
  (band `(a,1)`, `a = 2^{-t} ≥ 1/2`, `log(1/a) ≤ 1`); Chernoff at `u = x/2`.
* measurability of `X_t`, `H_t` and the fine fields at every real cutoff.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set
open HigherDimLFPP
open HigherDimLFPP.DGZ (cbox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- **Lemma 2.5(1) at real depth for the actual sharp fields** (`E21RealDepthSupMomentInput`),
no input. -/
theorem s10br_e21RealDepthSupMoment_sharp [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) :
    E21RealDepthSupMomentInput P (sourceSharp Hs fun k => (hH k).continuous) := by
  intro u r hu hr
  obtain ⟨C, hC, hbound⟩ := sharp_field_exp_sup_abs K.2 hr.le hu
  refine ⟨C, hC, fun t => ?_⟩
  obtain ⟨hint, hle⟩ := hbound hW (dyadicScale t).2 (dyadicScale_le_one t) (hH t) (0 : Space d)
  refine ⟨hint, hle.trans (Real.exp_le_exp.mpr ?_)⟩
  rw [log_inv_dyadicScale]
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have ht : (0 : ℝ) ≤ t := t.2
  have : (t : ℝ) * Real.log 2 ≤ t := by
    calc (t : ℝ) * Real.log 2 ≤ t * 1 := mul_le_mul_of_nonneg_left hl2 ht
      _ = t := mul_one _
  nlinarith

/-- **Lemma 2.5(1) at every real cutoff for the actual stationary field**
(`E21RealDepthSupMomentInput` for `X`), no input. -/
theorem s10br_e21RealDepthSupMoment_stationary [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d) :
    E21RealDepthSupMomentInput P (sourceStationary ρ Fd) := by
  intro u r hu hr
  obtain ⟨C, hC, hbound⟩ := stationary_field_exp_sup_abs_real K ρ hW hF
    (cbox (0 : Space d) r) (HigherDimLQGMetric.DGZ.isCompact_cbox _ _).isBounded u hu
  exact ⟨C, hC, fun t => hbound t⟩

/-- **`E21RealDepthSupGaussianInput` for the actual sharp fields, no input** (Lemma 2.4 with
Lemma 2.5(1) at bounded depth): for `t ≤ 1`,
`P[x < sup_{cbox(0,r)} |H_t|] ≤ 2 e^{M²/2} e^{-x²/4}`. -/
theorem s10br_e21RealDepthSupGaussian_sharp [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) :
    E21RealDepthSupGaussianInput P (sourceSharp Hs fun k => (hH k).continuous) := by
  have hP := hW.isProbabilityMeasure
  intro r hr
  obtain ⟨L₀, hL₀, hinc⟩ := exists_norm_bandVec_sub_sq_le K.2
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = L₀ + 1 := ⟨_, rfl⟩
  have hL : 0 < L := by rw [hLdef]; linarith
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ : ℝ, ℓ = (d : ℝ) * Real.log (4 * r + 1) := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = SupB.supMean d L 1 ℓ := ⟨_, rfl⟩
  refine ⟨2 * Real.exp (M ^ 2 / 2), 1 / 4, by positivity, by norm_num, fun t ht x hx => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (dyadicScale t).1 := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; exact (dyadicScale t).2
  have ha1 : a ≤ 1 := by rw [ha]; exact dyadicScale_le_one t
  have ht1 : (t : ℝ) ≤ 1 := by exact_mod_cast ht
  have ha2 : 1 / 2 ≤ a := by
    rw [ha]
    change (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(t : ℝ))
    calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hband : IsBandVersion P W K.1 a 1 (Hs t) := by rw [ha]; exact hH t
  have hinc' : ∀ z w : Rd d,
      ‖bandVec K.1 a 1 z - bandVec K.1 a 1 w‖ ^ 2 ≤ L * ‖z - w‖ ^ 2 / a ^ 2 := by
    intro z w
    refine (hinc a ha0 1 z w).trans ?_
    gcongr
    rw [hLdef]; linarith
  have hV : Real.log (1 / a) ≤ 1 := by
    have h1 : 1 / a ≤ 2 := by rw [div_le_iff₀ ha0]; linarith
    have h2 : Real.log (1 / a) ≤ Real.log 2 := Real.log_le_log (by positivity) h1
    have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hℓ : (d : ℝ) * Real.log (2 * r / a + 1) ≤ ℓ := by
    rw [hℓdef]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
    apply Real.log_le_log (by positivity)
    have : 2 * r / a ≤ 4 * r := by rw [div_le_iff₀ ha0]; nlinarith
    linarith
  obtain ⟨hint, hmom⟩ := band_exp_sup_abs K.2 hW ha0 ha1 hband hL hinc' one_pos hV
    (0 : Space d) hr.le hℓ (u := x / 2) (by positivity)
  rw [← hMdef] at hmom
  -- Chernoff at `u = x/2`
  set S : Ω → ℝ := fun ω => ⨆ z : Osc.box (0 : Space d) r, |Hs t z ω| with hS
  have hsub : {ω | x < ⨆ z : cbox (0 : Space d) r,
      |(sourceSharp Hs (fun k => (hH k).continuous) t ω) z|} ⊆
      {ω | Real.exp (x / 2 * x) ≤ Real.exp (x / 2 * S ω)} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    have : x < S ω := hω
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left this.le (by positivity))
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => (Real.exp_pos (x / 2 * S ω)).le) hint (Real.exp (x / 2 * x))
  have hprob : P.real {ω | Real.exp (x / 2 * x) ≤ Real.exp (x / 2 * S ω)} ≤
      2 * Real.exp (x / 2 * M + (x / 2) ^ 2 * 1 / 2) / Real.exp (x / 2 * x) := by
    rw [le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact hmk.trans hmom
  refine (measureReal_mono hsub).trans (hprob.trans ?_)
  rw [div_eq_mul_inv, ← Real.exp_neg, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (x / 2 - M)]

/-! ### Measurability at every real cutoff -/

theorem s10br_measX [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} {K : NoiseKernel d} {Fd : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d) :
    ∀ t : ℝ≥0, ∀ x, Measurable (fun ω => sourceStationary ρ Fd t ω x) := fun t x =>
  (ContinuousMap.measurable_eval x).comp (measurable_sourceStationary ρ hF.measurable t)

theorem s10br_measH [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} {K : NoiseKernel d} {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) :
    ∀ t : ℝ≥0, ∀ x, Measurable (fun ω => sourceSharp Hs (fun k => (hH k).continuous) t ω x) :=
  fun t x => (hH t).measurable x

theorem s10br_measF [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} {K : NoiseKernel d} {Fd : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k)) :
    ∀ r : CutoffPair, ∀ x, Measurable
      (fun ω => sourceFine ρ Fd Hs (fun k => (hH k).continuous) r ω x) := fun r x =>
  (ContinuousMap.measurable_eval x).comp (measurable_sourceFine ρ hF.measurable
    (fun k => (hH k).continuous) (fun k => (hH k).measurable) r)

end PositiveQMetric

#print axioms PositiveQMetric.s10br_e21RealDepthSupMoment_sharp
#print axioms PositiveQMetric.s10br_e21RealDepthSupMoment_stationary
#print axioms PositiveQMetric.s10br_e21RealDepthSupGaussian_sharp
#print axioms PositiveQMetric.s10br_measX
#print axioms PositiveQMetric.s10br_measH
#print axioms PositiveQMetric.s10br_measF
