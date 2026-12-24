import NonposCharge.Proofs.S08MeanHyp

/-!
# `StC7`, part 1: the gain from the logarithm at one dyadic scale, for every `d ≥ 1`

`hyp_le_log`: `hypInt f ≤ 2σ^{-1/2} + (16/log(1/σ)) ‖f‖₂²`, if `‖f‖₁ ≤ σ^{-1/8}`. (The library version `Mean.hyp_le_log` asks for `‖f‖₁ ≤ σ^{3/4}`, which needs `d ≥ 3`.) `scale_le_log`: the integral over `σ ∈ (2^{-(k+1)}, 2^{-k}]`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open NonposCharge.Proofs.Mean (hypInt hyp_zero hyp_interp hyp_le_two dy volume_dy lint_dy_inv)
open scoped NNReal ENNReal

namespace ChargeContinuity.C7

universe w

theorem hyp_le_log {X : Type w} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {f : X → ℝ} (hf : MemLp f 2 μ) {σ : ℝ} (h0 : 0 < σ) (hσ1 : σ < 1)
    (h1 : eLpNorm f 1 μ ≤ ENNReal.ofReal (σ ^ (-(1 / 8) : ℝ))) :
    hypInt μ f ≤ ENNReal.ofReal (2 * σ ^ (-(1 / 2) : ℝ)) + ENNReal.ofReal (16 / Real.log (1 / σ)) * ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ := by
  set a := (eLpNorm f 2 μ).toReal with ha
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have ha' : eLpNorm f 2 μ = ENNReal.ofReal a := (ENNReal.ofReal_toReal hf.2.ne).symm
  have hA : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ = ENNReal.ofReal (a ^ 2) := by rw [← NonposCharge.Proofs.Mean.eLpNorm_two_sq, ha', ENNReal.ofReal_pow ha0]
  have hℓ : 0 < Real.log (1 / σ) := Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ h0).2 hσ1)
  by_cases hcase : a ^ 2 ≤ σ ^ (-(1 / 2) : ℝ)
  · refine (hyp_le_two μ hf).trans (le_add_right ?_)
    rw [hA, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul zero_le_two]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · push Not at hcase
    refine le_add_left ?_
    set b := σ ^ (-(1 / 8) : ℝ) with hb
    have hb0 : 0 < b := Real.rpow_pos_of_pos h0 _
    have h2 : σ ^ (-(1 / 4) : ℝ) ≤ a := by
      refine le_of_sq_le_sq ?_ ha0
      refine le_trans (le_of_eq ?_) hcase.le
      rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num
    have hba : b ≤ a := (Real.rpow_le_rpow_of_exponent_ge h0 hσ1.le (by norm_num)).trans h2
    have h3 : Real.log (1 / σ) / 8 ≤ Real.log (a / b) := by
      rw [Real.log_div (hb0.trans_le hba).ne' hb0.ne', hb, Real.log_rpow h0, one_div, Real.log_inv]
      have := Real.log_le_log (Real.rpow_pos_of_pos h0 _) h2
      rw [Real.log_rpow h0] at this
      linarith
    refine (hyp_interp μ hf ha' h1 hb0 hba).trans ?_
    rw [hA, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) hℓ]
    nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg a), sq_nonneg a]

variable {Y : Type} [MeasurableSpace Y] (ν : Measure Y) {X : Type w} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {m : X → ℝ × Y → ℝ} {C₀ : ℝ} {t : ℝ≥0∞} {s : Set ℝ} {k : ℕ}

/-- One scale, with the gain `1/k`. -/
theorem scale_le_log (hC : 0 ≤ C₀) (hk : 1 ≤ k) (hm : ∀ q, MemLp (fun x => m x q) 2 μ)
    (hE : ∀ σ ∈ s, σ ∈ dy k → ∫⁻ y, ∫⁻ x, ENNReal.ofReal (m x (σ, y) ^ 2) ∂μ ∂ν ≤ ENNReal.ofReal (C₀ / σ) * t)
    (hs : ∀ σ ∉ s, ∀ y, (fun x => m x (σ, y)) =ᵐ[μ] 0) {D : Set Y} (hD : MeasurableSet D) (hsD : ∀ σ ∈ s, ∀ y ∉ D, (fun x => m x (σ, y)) =ᵐ[μ] 0) {B' : ℝ} (hB : B' ≤ (2 : ℝ) ^ ((k : ℝ) / 8))
    (h1 : ∀ σ ∈ s, ∀ y, eLpNorm (fun x => m x (σ, y)) 1 μ ≤ ENNReal.ofReal B') :
    ∫⁻ σ in dy k, ∫⁻ y, hypInt μ (fun x => m x (σ, y)) ∂ν ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ (-(k : ℝ) / 2)) * ν D + ENNReal.ofReal (24 / k) * (ENNReal.ofReal C₀ * t) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h2k : (2 : ℝ) ^ (-(k : ℝ)) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one, one_div]]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (by exact_mod_cast hk))
  set w : ℝ := (2 : ℝ) ^ (((k : ℝ) + 1) / 2) with hw
  have hw0 : 0 < w := by positivity
  have hpt : ∀ σ ∈ dy k, ∫⁻ y, hypInt μ (fun x => m x (σ, y)) ∂ν ≤ ENNReal.ofReal (2 * w) * ν D + ENNReal.ofReal (24 / k) * (ENNReal.ofReal (C₀ / σ) * t) := by
    intro σ hσ
    by_cases h : σ ∈ s
    · have h0 : 0 < σ := (Real.rpow_pos_of_pos two_pos _).trans hσ.1
      have hσ1 : σ < 1 := (hσ.2.trans h2k).trans_lt (by norm_num)
      have hlog : k * Real.log 2 ≤ Real.log (1 / σ) := by
        have := Real.log_le_log h0 hσ.2
        rw [Real.log_rpow two_pos] at this
        rw [one_div, Real.log_inv]; linarith
      have hl2 := Real.log_two_gt_d9
      have hℓ : 0 < Real.log (1 / σ) := lt_of_lt_of_le (by positivity) hlog
      have hL1 : ∀ y, eLpNorm (fun x => m x (σ, y)) 1 μ ≤ ENNReal.ofReal (σ ^ (-(1 / 8) : ℝ)) := fun y => by
        refine (h1 σ h y).trans (ENNReal.ofReal_le_ofReal (hB.trans ?_))
        refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow_of_nonpos h0 hσ.2 (by norm_num))
        rw [← Real.rpow_mul zero_le_two]; congr 1; ring
      have hwσ : σ ^ (-(1 / 2) : ℝ) ≤ w := by
        refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos two_pos _) hσ.1.le (by norm_num)).trans_eq ?_
        rw [← Real.rpow_mul zero_le_two, hw]; congr 1; ring
      have hy : ∀ y, hypInt μ (fun x => m x (σ, y)) ≤ D.indicator (fun _ => ENNReal.ofReal (2 * w)) y +
          ENNReal.ofReal (24 / k) * ∫⁻ x, ENNReal.ofReal (m x (σ, y) ^ 2) ∂μ := fun y => by
        by_cases hy : y ∈ D
        · rw [indicator_of_mem hy]
          refine (hyp_le_log μ (hm (σ, y)) h0 hσ1 (hL1 y)).trans (add_le_add (ENNReal.ofReal_le_ofReal (by linarith)) (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _))
          rw [div_le_div_iff₀ hℓ hk0]; nlinarith
        · rw [hyp_zero μ (hsD σ h y hy)]; exact zero_le
      refine (lintegral_mono hy).trans ?_
      rw [lintegral_add_left (measurable_const.indicator hD), lintegral_indicator_const hD, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact add_le_add le_rfl (mul_le_mul_right (hE σ h hσ) _)
    · have : ∀ y, hypInt μ (fun x => m x (σ, y)) = 0 := fun y => hyp_zero μ (hs σ h y)
      simp [this]
  refine (setLIntegral_mono' measurableSet_Ioc hpt).trans ?_
  rw [lintegral_add_left measurable_const, setLIntegral_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine add_le_add ?_ (mul_le_mul_right (lint_dy_inv hC k t) _)
  rw [mul_right_comm]
  refine mul_le_mul_left ?_ _
  have hvd := volume_dy k
  rw [dy] at hvd
  rw [hvd, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_assoc, hw, ← Real.rpow_add two_pos]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)) zero_le_two

end ChargeContinuity.C7
