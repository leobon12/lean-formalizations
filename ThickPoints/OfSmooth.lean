import ThickPoints.OfCore
import ThickPoints.LaBand
import ThickPoints.SkelRT3
import PositiveQMetric.Prelim.E21PolynomialOscillation
import NonposCharge.Proofs.S16PolExp

/-!
# E0a, E0b, without hypotheses

For a smooth kernel and `d ≥ 3` the shell exponents of the bands are `La.band_shell`, and the oscillation is the polynomial tail of `PositiveQMetric`. So nothing of Section 2 is needed, and the support of the kernel need not be in the unit ball.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge
open HigherDimLQGMetric.DGZ (acrossDist isWhiteNoise_neg isBandVersion_neg)
open scoped unitInterval ENNReal

namespace ThickPoints.Of

variable {d : ℕ}

theorem isDyadicRealization {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {K : Space d → ℝ} {H : ℕ → Space d → Ω → ℝ} (hW : IsWhiteNoise P W) (hH : IsBandSequence P W K H) :
    HigherDimLQGMetric.DGZ.IsDyadicRealization K P (fun f ω => -W f ω) (fun n x ω => -H n x ω) where
  whiteNoise := isWhiteNoise_neg hW
  band n := by
    have h := isBandVersion_neg (hH n)
    rwa [neg_zero, Real.rpow_zero, Real.rpow_neg zero_le_two, Real.rpow_natCast, ← inv_pow] at h

theorem ae_smallOsc_smooth [NeZero d] (K : NoiseKernel d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {H : ℕ → Space d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (hH : IsBandSequence P W K.1 H) : ∀ᵐ ω ∂P, SmallOsc fun n x => H n x ω := by
  have key : ∀ m : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ z ∈ cube (d := d) 2, ∀ w ∈ cube (d := d) 2, ‖z - w‖ ≤ √d * (2 : ℝ)⁻¹ ^ n → |H n z ω - H n w ω| ≤ 1 / ((m : ℝ) + 1) * n := by
    intro m
    obtain ⟨A, c, hA, hc, h⟩ := sharp_field_polynomial_oscillation_tail K.2 (Real.sqrt_nonneg (d : ℝ)) zero_le_two le_rfl (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)) (0 : Space d)
    have hs := NonposCharge.Proofs.summable_exp_log hc A 0
    simp only [zero_mul, Real.exp_zero, one_mul] at hs
    let B : ℕ → Set Ω := fun n => {ω | ∃ x ∈ HigherDimLFPP.Osc.box (0 : Space d) 2, ∃ z ∈ HigherDimLFPP.Osc.box x (√d * ((1 + (n : ℝ)) ^ (0 : ℝ) * (2 : ℝ) ^ (-(n : ℝ)))),
      ∃ w ∈ HigherDimLFPP.Osc.box x (√d * ((1 + (n : ℝ)) ^ (0 : ℝ) * (2 : ℝ) ^ (-(n : ℝ)))), 1 / ((m : ℝ) + 1) * n < |H n z ω - H n w ω|}
    have hb : ∀ᶠ n : ℕ in atTop, P (B n) ≤ ENNReal.ofReal (A * Real.exp (-c * (n : ℝ) ^ 2 / Real.log (n + 2))) := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n hn
      have h1 := hH n
      rw [IsBand, neg_zero, Real.rpow_zero] at h1
      exact hn hW h1
    obtain ⟨N, hN⟩ := eventually_atTop.1 hb
    have hsum : ∑' n, P (B (n + N)) ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n => hN (n + N) (Nat.le_add_left _ _))
      exact ((summable_nat_add_iff N).2 hs).tsum_ofReal_ne_top
    filter_upwards [ae_eventually_notMem hsum] with ω hω
    obtain ⟨M, hM⟩ := eventually_atTop.1 hω
    refine eventually_atTop.2 ⟨M + N, fun n hn z hz w _ hzw => ?_⟩
    have h1 := hM (n - N) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at h1
    by_contra hcon
    refine h1 ⟨z, fun i => by simpa using hz i, z, fun i => ?_, w, fun i => ?_, not_le.1 hcon⟩
    · rw [sub_self, abs_zero]; positivity
    · have h2 : |w i - z i| ≤ ‖w - z‖ := PiLp.norm_apply_le (w - z) i
      rw [Real.rpow_zero, one_mul, Real.rpow_neg zero_le_two, Real.rpow_natCast, ← inv_pow]
      exact h2.trans ((norm_sub_rev w z).trans_le hzw)
  filter_upwards [ae_all_iff.2 key] with ω h δ hδ
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  filter_upwards [h m] with n hn z hz w hw hzw
  exact (hn z hz w hw hzw).trans (by gcongr)

/-- For a smooth kernel and `d ≥ 3`: `A_n^ξ / t_n → -charge K ξ` almost surely, in every universe. -/
theorem ae_tendsto_passageHeight_smooth [NeZero d] (K : NoiseKernel d) (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    {H : ℕ → Space d → Ω → ℝ} (hW : IsWhiteNoise P W) (hH : IsBandSequence P W K.1 H) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => passageHeight ξ n (fun x => H n x ω) (crossings d) / bandTime n) atTop (𝓝 (-charge K ξ)) := by
  filter_upwards [La.band_shell K ξ hd hξ 0 1 one_pos P _ _ (isDyadicRealization hW hH)] with ω h
  rw [mul_one, neg_sub] at h
  exact tendsto_passageHeight (by omega) hξ (fun n => (hH n).continuous ω) h

/-- Without a slope: `A_n / t_n` is in the end in `[-charge - η, -charge + d/ξ + η]`. -/
theorem ae_annularHeight_near_smooth [NeZero d] (K : NoiseKernel d) (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    {H : ℕ → Space d → Ω → ℝ} (hW : IsWhiteNoise P W) (hH : IsBandSequence P W K.1 H) :
    ∀ᵐ ω ∂P, ∀ η > 0, ∀ᶠ n : ℕ in atTop, -charge K ξ - η ≤ annularHeight (fun x => H n x ω) / bandTime n ∧ annularHeight (fun x => H n x ω) / bandTime n ≤ -charge K ξ + d / ξ + η := by
  filter_upwards [ae_tendsto_passageHeight_smooth K hd hξ hW hH, ae_smallOsc_smooth K hW hH] with ω h1 h2 η hη
  exact annularHeight_near (by omega) hξ (fun n => (hH n).continuous ω) h2 h1 hη

theorem main_E0a : RT3.StE0a := by
  intro d _ K a hd ha ξ hξ
  obtain ⟨W, hW⟩ := HigherDimLFPP.exists_isWhiteNoise d
  have hP := HigherDimLFPP.IsWhiteNoise.isProbabilityMeasure hW
  choose H hH using fun n : ℕ => HigherDimLFPP.exists_isBandVersion K.2 hW (Real.rpow_pos_of_pos two_pos (-(n : ℝ))) ((2 : ℝ) ^ (-(0 : ℝ)))
  have hH' : IsBandSequence _ W K.1 H := hH
  obtain ⟨ω, h1, h2, h3⟩ := ((ae_tendsto_passageHeight_smooth K hd hξ hW hH').and ((ae_smallOsc_smooth K hW hH').and (ha _ W H hW hH'))).exists
  exact slope_bounds (by omega) hξ (fun n => (hH n).continuous ω) h2 h1 h3

/-- E0b: `(SL)` from `a > 0` and the lower bound. -/
theorem main_E0b : RT3.StE0b := by
  intro d _ K a ha h η hη
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  refine ⟨max (1 / η) (max (d / η) (d / a)), le_max_left _ _, ?_⟩
  have h1 := h (max (1 / η) (max (d / η) (d / a))) (lt_max_of_lt_left (by positivity))
  have h2 : (d : ℝ) / max (1 / η) (max (d / η) (d / a)) ≤ η :=
    (div_le_div_of_nonneg_left hd.le (by positivity) ((le_max_left _ _).trans (le_max_right _ _))).trans_eq (by field_simp)
  have h3 : (d : ℝ) / max (1 / η) (max (d / η) (d / a)) ≤ a :=
    (div_le_div_of_nonneg_left hd.le (by positivity) ((le_max_right _ _).trans (le_max_right _ _))).trans_eq (by field_simp)
  constructor <;> linarith

end ThickPoints.Of
