import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Moments.Basic

/-!
# Proposition 10.5 (`prop:canonsystem`), part (b): expectations from bounds for probabilities

`integral_limit`: `E[Y] = 1` for a limit `Y` of variables `y_n ≥ 0` with `E[y_n] = 1` and bounded second moments. The convergence is only used through upper bounds for the probabilities of the two tails along subsequences,
as `PartKey` gives them.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S10Can

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {μ : Measure Ω'}

theorem fatou_tail {y : ℕ → Ω → ℝ} (hy : ∀ n, Measurable (y n)) (h0 : ∀ n o, 0 ≤ y n o) {Y : Ω' → ℝ} (hY : AEMeasurable Y μ) (hY0 : ∀ a, 0 ≤ Y a)
    (h : ∀ c : ℝ, 0 < c → ∀ ε : ℝ≥0∞, (∃ᶠ n in atTop, P {o | c < y n o} ≤ ε) → μ {a | c < Y a} ≤ ε) :
    ∫⁻ a, ENNReal.ofReal (Y a) ∂μ ≤ liminf (fun n => ∫⁻ o, ENNReal.ofReal (y n o) ∂P) atTop := by
  rw [lintegral_eq_lintegral_meas_lt μ (Eventually.of_forall hY0) hY]
  simp only [fun n => lintegral_eq_lintegral_meas_lt P (Eventually.of_forall (h0 n)) (hy n).aemeasurable]
  have hm : ∀ n, Measurable fun c : ℝ => P {o | c < y n o} := fun n =>
    Antitone.measurable fun c c' hcc => measure_mono fun o (ho : c' < y n o) => lt_of_le_of_lt hcc ho
  refine le_trans (setLIntegral_mono (Measurable.liminf hm) fun c hc => ?_) (lintegral_liminf_le hm)
  refine le_of_forall_gt fun ε hε => ?_
  obtain ⟨ε', h1, h2⟩ := exists_between hε
  exact (h c hc ε' ((frequently_lt_of_liminf_lt (by isBoundedDefault) h1).mono fun n hn => hn.le)).trans_lt h2

theorem integral_limit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] {y : ℕ → Ω → ℝ} (hy : ∀ n, Measurable (y n)) (h0 : ∀ n o, 0 ≤ y n o)
    (h1 : ∀ n, ∫⁻ o, ENNReal.ofReal (y n o) ∂P = 1) {C : ℝ≥0∞} (hC : C ≠ ∞) (h2 : ∀ n, ∫⁻ o, ENNReal.ofReal (y n o) ^ 2 ∂P ≤ C) {Y : Ω' → ℝ≥0∞}
    (hY : AEMeasurable Y μ)
    (hup : ∀ c : ℝ, 0 < c → ∀ ε : ℝ≥0∞, (∃ᶠ n in atTop, P {o | c < y n o} ≤ ε) → μ {a | ENNReal.ofReal c < Y a} ≤ ε)
    (hlow : ∀ c : ℝ, 0 < c → ∀ ε : ℝ≥0∞, (∃ᶠ n in atTop, P {o | y n o < c} ≤ ε) → μ {a | Y a < ENNReal.ofReal c} ≤ ε) :
    ∫⁻ a, Y a ∂μ = 1 := by
  have hfin : ∀ᵐ a ∂μ, Y a ≠ ∞ := by
    have h3 : ∀ m : ℕ, μ {a | ¬ Y a ≠ ∞} ≤ (((m : ℕ) + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun m => by
      have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      refine (measure_mono fun a (ha : ¬ Y a ≠ ∞) => ?_).trans (hup ((m + 1 : ℕ) : ℝ) hm _ (Eventually.of_forall fun n => ?_).frequently)
      · change ENNReal.ofReal _ < Y a
        rw [not_not.1 ha]; exact ENNReal.ofReal_lt_top
      · have h4 := meas_ge_le_lintegral_div (μ := P) (hy n).ennreal_ofReal.aemeasurable (ε := ((m + 1 : ℕ) : ℝ≥0∞))
          (by exact_mod_cast Nat.succ_ne_zero m) (ENNReal.natCast_ne_top _)
        rw [h1 n, one_div] at h4
        refine (measure_mono fun o (ho : _ < y n o) => ?_).trans h4
        change _ ≤ ENNReal.ofReal (y n o)
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal ho.le
    have h5 : Tendsto (fun m : ℕ => (((m : ℕ) + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    exact ae_iff.2 (le_antisymm (ge_of_tendsto' h5 h3) zero_le)
  have hYr : ∫⁻ a, Y a ∂μ = ∫⁻ a, ENNReal.ofReal (Y a).toReal ∂μ := lintegral_congr_ae (hfin.mono fun a ha => (ENNReal.ofReal_toReal ha).symm)
  apply le_antisymm
  · rw [hYr]
    refine (fatou_tail (P := P) (μ := μ) hy h0 (Y := fun a => (Y a).toReal) hY.ennreal_toReal (fun a => ENNReal.toReal_nonneg) fun c hc ε hε => ?_).trans ?_
    · refine (measure_mono fun a (ha : c < (Y a).toReal) => ?_).trans (hup c hc ε hε)
      exact (ENNReal.ofReal_lt_iff_lt_toReal hc.le fun h => by rw [h] at ha; exact absurd ha (not_lt.2 hc.le)).2 ha
    · simp only [h1, liminf_const, le_refl]
  · -- the lower bound
    have key : ∀ M : ℕ, 1 ≤ M → (1 : ℝ≥0∞) ≤ C / M + ∫⁻ a, Y a ∂μ := fun M hM => by
      have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
      have hMC : (M : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top M
      have hf := fatou_tail (P := P) (μ := μ) (y := fun n o => max (M - y n o) 0) (fun n => (measurable_const.sub (hy n)).max measurable_const)
        (fun n o => le_max_right _ _) (Y := fun a => max (M - (Y a).toReal) 0) ((aemeasurable_const.sub hY.ennreal_toReal).max aemeasurable_const)
        (fun a => le_max_right _ _) fun c hc ε hε => by
          by_cases hcM : 0 < (M : ℝ) - c
          · refine le_trans (measure_mono_ae ?_) (hlow (M - c) hcM ε (hε.mono fun n hn => (measure_mono fun o (ho : y n o < M - c) => ?_).trans hn))
            · filter_upwards [hfin] with a ha h
              rcases lt_max_iff.1 (show c < max ((M : ℝ) - (Y a).toReal) 0 from h) with h | h
              · exact (ENNReal.lt_ofReal_iff_toReal_lt ha).2 (by linarith)
              · exact absurd h (not_lt.2 hc.le)
            · exact lt_max_of_lt_left (by linarith : c < M - y n o)
          · refine le_trans (le_of_eq ?_) zero_le
            convert measure_empty (μ := μ)
            refine eq_empty_of_forall_notMem fun a ha => ?_
            rcases lt_max_iff.1 (show c < max ((M : ℝ) - (Y a).toReal) 0 from ha) with h | h
            · linarith [ENNReal.toReal_nonneg (a := Y a)]
            · exact absurd h (not_lt.2 hc.le)
      have hn : ∀ n, ∫⁻ o, ENNReal.ofReal (max (M - y n o) 0) ∂P + 1 ≤ M + C / M := fun n => by
        rw [← h1 n, ← lintegral_add_right _ (hy n).ennreal_ofReal]
        calc ∫⁻ o, (ENNReal.ofReal (max (M - y n o) 0) + ENNReal.ofReal (y n o)) ∂P ≤ ∫⁻ o, (M + ENNReal.ofReal (y n o) ^ 2 / M) ∂P := by
              refine lintegral_mono fun o => ?_
              have e1 : (M : ℝ≥0∞) = ENNReal.ofReal M := (ENNReal.ofReal_natCast M).symm
              rw [e1, ← ENNReal.ofReal_pow (h0 n o), ← ENNReal.ofReal_div_of_pos hM0, ← ENNReal.ofReal_add (le_max_right _ _) (h0 n o),
                ← ENNReal.ofReal_add hM0.le (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              rcases le_total (M : ℝ) (y n o) with h | h
              · rw [max_eq_right (by linarith), zero_add]
                have : y n o ≤ y n o ^ 2 / M := by rw [le_div_iff₀ hM0]; nlinarith [h0 n o]
                linarith
              · rw [max_eq_left (by linarith)]
                have : 0 ≤ y n o ^ 2 / M := by positivity
                linarith
          _ = M + (∫⁻ o, ENNReal.ofReal (y n o) ^ 2 ∂P) / M := by
              rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
              simp only [div_eq_mul_inv]
              rw [lintegral_mul_const _ ((hy n).ennreal_ofReal.pow_const 2)]
          _ ≤ M + C / M := add_le_add le_rfl (ENNReal.div_le_div_right (h2 n) _)
      have hb : ∫⁻ a, ENNReal.ofReal (max (M - (Y a).toReal) 0) ∂μ + 1 ≤ M + C / M := by
        have h3 : ∫⁻ a, ENNReal.ofReal (max (M - (Y a).toReal) 0) ∂μ ≤ M + C / M - 1 :=
          hf.trans ((liminf_le_liminf (Eventually.of_forall fun n => ENNReal.le_sub_of_add_le_right ENNReal.one_ne_top (hn n))).trans (by simp))
        calc _ ≤ (M + C / M - 1) + 1 := add_le_add h3 le_rfl
          _ = M + C / M := tsub_add_cancel_of_le ((by exact_mod_cast hM : (1 : ℝ≥0∞) ≤ M).trans le_self_add)
      have hMle : (M : ℝ≥0∞) ≤ ∫⁻ a, ENNReal.ofReal (max (M - (Y a).toReal) 0) ∂μ + ∫⁻ a, Y a ∂μ := by
        rw [← lintegral_add_right' _ hY]
        calc (M : ℝ≥0∞) = ∫⁻ _, (M : ℝ≥0∞) ∂μ := by rw [lintegral_const, measure_univ, mul_one]
          _ ≤ _ := lintegral_mono_ae (hfin.mono fun a ha => by
            conv_rhs => rw [← ENNReal.ofReal_toReal ha]
            rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg, ← ENNReal.ofReal_add (le_max_right _ _) ENNReal.toReal_nonneg, ← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal (by linarith [le_max_left ((M : ℝ) - (Y a).toReal) 0]))
      have h4 : (M : ℝ≥0∞) + 1 ≤ M + (C / M + ∫⁻ a, Y a ∂μ) := by
        calc (M : ℝ≥0∞) + 1 ≤ (∫⁻ a, ENNReal.ofReal (max (M - (Y a).toReal) 0) ∂μ + ∫⁻ a, Y a ∂μ) + 1 := add_le_add hMle le_rfl
          _ = (∫⁻ a, ENNReal.ofReal (max (M - (Y a).toReal) 0) ∂μ + 1) + ∫⁻ a, Y a ∂μ := by rw [add_right_comm]
          _ ≤ (M + C / M) + ∫⁻ a, Y a ∂μ := add_le_add hb le_rfl
          _ = _ := add_assoc _ _ _
      exact (ENNReal.add_le_add_iff_left hMC).1 h4
    have h5 : Tendsto (fun M : ℕ => C / M + ∫⁻ a, Y a ∂μ) atTop (𝓝 (0 + ∫⁻ a, Y a ∂μ)) := by
      refine Tendsto.add ?_ tendsto_const_nhds
      have := ENNReal.Tendsto.const_mul (a := C) ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hC)
      simpa only [mul_zero, div_eq_mul_inv] using this
    rw [zero_add] at h5
    exact ge_of_tendsto h5 (eventually_atTop.2 ⟨1, key⟩)

end NonposCharge.Proofs.S10Can
