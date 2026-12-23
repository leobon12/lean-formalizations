import NonposCharge.Proofs.S06MomDet
import NonposCharge.Proofs.S06Ins

/-!
# Proposition 6.4 (`prop:coarse`): a coarse sum along a path

`coarse_path`: if the cost of a step of size at most `2s` from `u` is at most `κ s e^{M u}` and `M u ≤ ξ f` on the ball `B(u,s)`, then the total cost along a path is at most
`2 κ len_f`. This replaces the points `y_i` of the text. `cov_osc`: the oscillation of the insertions at distance `P₁(m) 2^{-m}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLFPP (IsPcwC1Path lfppLength lfppIntegrand)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S08Coa

variable {d : ℕ}

/-- The points on the path with steps between `s` and `2s`. -/
theorem coarse_path {ξ : ℝ} {f : Space d → ℝ} (hf : Continuous f) {U : Set (Space d)} {γ : ℝ → Space d} {x y : Space d}
    (hγ : IsPcwC1Path γ x y) (hU : MapsTo γ (Icc 0 1) U) {s κ : ℝ} (hs : 0 < s) (hκ : 0 ≤ κ) (hxy : s ≤ ‖y - x‖) {M : Space d → ℝ}
    (hM : ∀ u ∈ U, ∀ z ∈ Metric.closedBall u s, M u ≤ ξ * f z) {E : Space d → Space d → ℝ≥0∞} (hE0 : ∀ a, a ∈ U → E a a = 0)
    (hEs : ∀ a b, E a b = E b a) (hEt : ∀ a b c, E a c ≤ E a b + E b c)
    (hstep : ∀ u ∈ U, ∀ u' ∈ U, ‖u' - u‖ ≤ 2 * s → E u u' ≤ ENNReal.ofReal (κ * (Real.exp (M u) * s))) :
    E x y ≤ ENNReal.ofReal (2 * κ * lfppLength ξ f γ) := by
  have huc : UniformContinuousOn γ (Icc 0 1) := isCompact_Icc.uniformContinuousOn_of_continuous hγ.continuousOn
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 huc s hs
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hn0 : (0 : ℝ) < n := (by positivity : 0 < 1 / δ).trans hn
  have hnd : 1 / (n : ℝ) < δ := by rw [div_lt_iff₀ hδ] at hn; rw [div_lt_iff₀ hn0]; linarith
  have hx : x ∈ U := by rw [← hγ.source]; exact hU (left_mem_Icc.2 zero_le_one)
  have hy : y ∈ U := by rw [← hγ.target]; exact hU (right_mem_Icc.2 zero_le_one)
  have hInn : ∀ a b : ℝ, a ≤ b → 0 ≤ ∫ t in a..b, lfppIntegrand ξ f γ t := fun a b hab =>
    intervalIntegral.integral_nonneg hab fun t _ => HigherDimLFPP.lfppIntegrand_nonneg ξ f γ t
  have key : ∀ k : ℕ, k ≤ n → ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ k / n ∧ ‖γ (k / n) - γ τ‖ ≤ s ∧
      E x (γ τ) ≤ ENNReal.ofReal (κ * ∫ t in (0 : ℝ)..τ, lfppIntegrand ξ f γ t) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0, le_rfl, by simp, by simp [hs.le], ?_⟩
      rw [hγ.source, hE0 x hx]; exact zero_le
    | succ k ih =>
      intro hk
      obtain ⟨τ, h0, hτk, hd1, hd2⟩ := ih (by omega)
      have hkn : ((k + 1 : ℕ) : ℝ) / n ≤ 1 := (div_le_one hn0).2 (by exact_mod_cast hk)
      have hkk : (k : ℝ) / n ≤ ((k + 1 : ℕ) : ℝ) / n := by gcongr; linarith
      have hτ' : τ ≤ ((k + 1 : ℕ) : ℝ) / n := hτk.trans hkk
      have hk0 : (0 : ℝ) ≤ (k : ℝ) / n := by positivity
      by_cases hc : ‖γ (((k + 1 : ℕ) : ℝ) / n) - γ τ‖ ≤ s
      · exact ⟨τ, h0, hτ', hc, hd2⟩
      · rw [not_le] at hc
        set σ := ((k + 1 : ℕ) : ℝ) / n with hσ
        have hσ0 : 0 ≤ σ := by positivity
        refine ⟨σ, hσ0, le_rfl, by simp [hs.le], ?_⟩
        have h1 : dist (γ σ) (γ (k / n)) < s := hδ' _ ⟨hσ0, hkn⟩ _ ⟨hk0, hkk.trans hkn⟩ (by
          rw [Real.dist_eq, hσ]
          have : ((k + 1 : ℕ) : ℝ) / n - k / n = 1 / n := by push_cast; ring
          rw [this, abs_of_pos (by positivity)]; exact hnd)
        rw [dist_eq_norm] at h1
        have h2 : ‖γ σ - γ τ‖ ≤ 2 * s := by
          have := norm_sub_le_norm_sub_add_norm_sub (γ σ) (γ (k / n)) (γ τ)
          linarith
        have hτU : γ τ ∈ U := hU ⟨h0, hτ'.trans hkn⟩
        have h3 := hstep _ hτU _ (hU ⟨hσ0, hkn⟩) h2
        have h4 := (hγ.subPath h0 hτ' hkn).exp_mul_le_lfppLength (ζ := ξ) hf hc.le (hM _ hτU)
        rw [HigherDimLFPP.lfppLength_subPath ξ f γ hτ'] at h4
        have h5 := hγ.intervalIntegrable_lfppIntegrand hf ξ
        have h6 := intervalIntegral.integral_add_adjacent_intervals (HigherDimLFPP.intervalIntegrable_of_sub h5 le_rfl h0 (hτ'.trans hkn))
          (HigherDimLFPP.intervalIntegrable_of_sub h5 h0 hτ' hkn)
        refine (hEt _ (γ τ) _).trans ((add_le_add hd2 h3).trans ?_)
        rw [← ENNReal.ofReal_add (mul_nonneg hκ (hInn _ _ h0)) (by positivity), ← h6, mul_add]
        exact ENNReal.ofReal_le_ofReal (add_le_add le_rfl (mul_le_mul_of_nonneg_left h4 hκ))
  obtain ⟨τ, h0, hτ1, hd1, hd2⟩ := key n le_rfl
  rw [div_self hn0.ne'] at hτ1 hd1
  rw [hγ.target] at hd1
  have h3 := hstep y hy _ (hU ⟨h0, hτ1⟩) (by rw [norm_sub_rev]; linarith)
  have h4 := hγ.revPath.exp_mul_le_lfppLength (ζ := ξ) hf (by rw [norm_sub_rev]; exact hxy) (hM y hy)
  rw [HigherDimLFPP.lfppLength_revPath] at h4
  have h5 := hγ.intervalIntegrable_lfppIntegrand hf ξ
  have h6 := intervalIntegral.integral_add_adjacent_intervals (HigherDimLFPP.intervalIntegrable_of_sub h5 le_rfl h0 hτ1)
    (HigherDimLFPP.intervalIntegrable_of_sub h5 h0 hτ1 le_rfl)
  have h7 : ∫ t in (0 : ℝ)..τ, lfppIntegrand ξ f γ t ≤ lfppLength ξ f γ := by
    rw [HigherDimLFPP.lfppLength_eq_integral, ← h6]; linarith [hInn _ _ hτ1]
  refine (hEt _ (γ τ) _).trans ((add_le_add hd2 ((hEs _ _).le.trans h3)).trans ?_)
  rw [← ENNReal.ofReal_add (mul_nonneg hκ (hInn _ _ h0)) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h8 := mul_le_mul_of_nonneg_left h7 hκ
  have h9 := mul_le_mul_of_nonneg_left h4 hκ
  linarith

variable [NeZero d]

/-- The oscillation of `C_m(·,w)` at distance `P₁(m) 2^{-m}` is at most `C log(m+2)`. -/
theorem cov_osc (hd : 3 ≤ d) (K : NoiseKernel d) (P₁ : Polynomial ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (m : ℕ), 1 ≤ m → ∀ a b w : Space d,
      ‖a - b‖ ≤ P₁.eval (m : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) → S.bandCov 0 m a w ≤ S.bandCov 0 m b w + C * Real.log ((m : ℝ) + 2) := by
  obtain ⟨R, hR⟩ := exists_isKernelRadius K
  obtain ⟨C₁, hC₁, h1⟩ := insertion_log_lower hd K (Polynomial.C 2 * P₁)
  obtain ⟨C₂, hC₂, h2⟩ := band_covariance_log hd K
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hR0 : 0 ≤ Real.log (2 * R) := Real.log_nonneg (by linarith [hR.1])
  set C₃ := Real.log (2 * R) + Real.log 2 + 2 * C₂ with hC₃
  have hC₃0 : 0 < C₃ := by positivity
  refine ⟨C₁ + C₃ / Real.log 2, by positivity, fun {Ω _ P} S m hm a b w hab => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hl : Real.log 2 ≤ Real.log ((m : ℝ) + 2) := log_two_le_log_nat m
  have hle : C₃ ≤ C₃ / Real.log 2 * Real.log ((m : ℝ) + 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]; exact mul_le_mul_of_nonneg_left hl hC₃0.le
  have hC1l : 0 ≤ C₁ * Real.log ((m : ℝ) + 2) := mul_nonneg hC₁.le (hl2.le.trans hl)
  have hnn : 0 ≤ S.bandCov 0 m b w := by
    rw [bandCov_eq_covInt S hm0.le]; exact covInt_nonneg K _ (scale_pos _) (scale_le hm0.le)
  have hup : S.bandCov 0 m a w ≤ m * Real.log 2 := by
    rw [bandCov_eq_covInt S hm0.le]
    refine (covInt_le K _ (scale_pos _) (scale_le hm0.le)).trans_eq ?_
    rw [log_scale_div, sub_zero]
  rw [add_mul]
  by_cases hc : ‖b - w‖ ≤ 2 * (P₁.eval (m : ℝ) * (2 : ℝ) ^ (-(m : ℝ)))
  · have h3 := h1 S m m (by simp) b w (hc.trans_eq (by simp [mul_assoc]))
    rw [NNReal.coe_natCast] at h3
    linarith
  · rw [not_le] at hc
    have hr : 0 ≤ P₁.eval (m : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) := (norm_nonneg _).trans hab
    have hb0 : 0 < ‖b - w‖ := by linarith
    have ha : ‖b - w‖ / 2 ≤ ‖a - w‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub b a w
      rw [norm_sub_rev b a] at this; linarith
    have ha0 : 0 < ‖a - w‖ := by linarith
    refine le_trans ?_ (add_le_add le_rfl (add_le_add hC1l hle))
    rw [zero_add]
    rcases le_or_gt 1 ‖a - w‖ with h3 | h3
    · have := bandCov_far_le S hR m h3
      rw [NNReal.coe_natCast] at this
      linarith
    · have h4 := (abs_le.1 (h2 S hm0 a w (by simpa using h3.le))).2
      have hne : a ≠ w := fun h => by rw [h, sub_self, norm_zero] at ha0; exact lt_irrefl _ ha0
      rw [ite_eq_right hne, sub_zero, neg_zero, Real.rpow_zero, min_mul_of_nonneg _ _ hl2.le, Real.logb, div_mul_cancel₀ _ hl2.ne', one_div, Real.log_inv] at h4
      have h5 : -Real.log ‖a - w‖ ≤ Real.log 2 - Real.log ‖b - w‖ := by
        have := Real.log_le_log (by positivity) ha
        rw [Real.log_div hb0.ne' two_ne_zero] at this
        linarith
      rcases le_or_gt ‖b - w‖ 1 with h6 | h6
      · have h7 := (abs_le.1 (h2 S hm0 b w (by simpa using h6))).1
        have hne' : b ≠ w := fun h => by rw [h, sub_self, norm_zero] at hb0; exact lt_irrefl _ hb0
        rw [ite_eq_right hne', sub_zero, neg_zero, Real.rpow_zero, min_mul_of_nonneg _ _ hl2.le, Real.logb, div_mul_cancel₀ _ hl2.ne', one_div, Real.log_inv] at h7
        have h8 : min ((m : ℝ) * Real.log 2) (-Real.log ‖a - w‖) ≤ min ((m : ℝ) * Real.log 2) (-Real.log ‖b - w‖) + Real.log 2 := by
          rcases min_choice ((m : ℝ) * Real.log 2) (-Real.log ‖b - w‖) with h | h <;> rw [h]
          · linarith [min_le_left ((m : ℝ) * Real.log 2) (-Real.log ‖a - w‖)]
          · linarith [min_le_right ((m : ℝ) * Real.log 2) (-Real.log ‖a - w‖)]
        linarith
      · have := Real.log_pos h6
        linarith [min_le_right ((m : ℝ) * Real.log 2) (-Real.log ‖a - w‖)]

end NonposCharge.Proofs.S08Coa
