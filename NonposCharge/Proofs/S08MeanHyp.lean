import NonposCharge.Proofs.S08MeanGau

/-!
# Proposition 8.5 (`prop:conc`), part 14: the interpolation bound and one dyadic scale

`hyp_le_two`: `hypInt f ≤ 2 ‖f‖₂²`. `hyp_le_log`: `hypInt f ≤ 2σ + (8/log(1/σ)) ‖f‖₂²`, if `‖f‖₁ ≤ σ^{3/4}`. `scale_le`, `scale_le_log`: the integrals over `σ ∈ (2^{-(k+1)}, 2^{-k}]`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Mean

universe w

section Hyp

variable {X : Type w} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem hyp_zero {f : X → ℝ} (h : f =ᵐ[μ] 0) : hypInt μ f = 0 := by
  have h1 : ∀ p, eLpNorm f p μ = 0 := fun p => by rw [eLpNorm_congr_ae h, eLpNorm_zero]
  simp [hypInt, h1]

omit [IsProbabilityMeasure μ] in
theorem hyp_map {Z : Type*} [MeasurableSpace Z] {g : X → Z} (hg : Measurable g) {f : Z → ℝ} (hf : Measurable f) : hypInt (μ.map g) f = hypInt μ (f ∘ g) := by
  simp only [hypInt, eLpNorm_map_measure hf.aestronglyMeasurable hg.aemeasurable]

/-- The last assertion of Lemma 8.4 for the exact `L²` norm. -/
theorem hyp_interp {f : X → ℝ} (hf : MemLp f 2 μ) {a b : ℝ} (ha : eLpNorm f 2 μ = ENNReal.ofReal a) (h1 : eLpNorm f 1 μ ≤ ENNReal.ofReal b) (hb : 0 < b) (hba : b ≤ a) :
    hypInt μ f ≤ ENNReal.ofReal (2 * a ^ 2 / (1 + Real.log (a / b))) :=
  gaussian_small_event_average.{w}.2 μ f a b hf h1 ha.le hb hba

theorem hyp_le_two {f : X → ℝ} (hf : MemLp f 2 μ) : hypInt μ f ≤ 2 * ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ := by
  rw [← eLpNorm_two_sq]
  set a := (eLpNorm f 2 μ).toReal with ha
  have ha' : eLpNorm f 2 μ = ENNReal.ofReal a := (ENNReal.ofReal_toReal hf.2.ne).symm
  rcases (ENNReal.toReal_nonneg : 0 ≤ a).eq_or_lt with h | h
  · rw [hyp_zero μ ((eLpNorm_eq_zero_iff hf.1 two_ne_zero).1 (by rw [ha', show a = 0 from h.symm, ENNReal.ofReal_zero]))]; exact zero_le
  · have h1 := hyp_interp μ hf ha' ((eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) hf.1).trans_eq ha') h le_rfl
    rw [div_self h.ne', Real.log_one, add_zero, div_one, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_pow h.le] at h1
    rw [ha']; simpa using h1

theorem hyp_le_log {f : X → ℝ} (hf : MemLp f 2 μ) {σ : ℝ} (h0 : 0 < σ) (hσ1 : σ < 1) (h1 : eLpNorm f 1 μ ≤ ENNReal.ofReal (σ ^ (3 / 4 : ℝ))) :
    hypInt μ f ≤ ENNReal.ofReal (2 * σ) + ENNReal.ofReal (8 / Real.log (1 / σ)) * ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ := by
  set a := (eLpNorm f 2 μ).toReal with ha
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have ha' : eLpNorm f 2 μ = ENNReal.ofReal a := (ENNReal.ofReal_toReal hf.2.ne).symm
  have hA : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ = ENNReal.ofReal (a ^ 2) := by rw [← eLpNorm_two_sq, ha', ENNReal.ofReal_pow ha0]
  have hℓ : 0 < Real.log (1 / σ) := Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ h0).2 hσ1)
  by_cases hcase : a ^ 2 ≤ σ
  · refine (hyp_le_two μ hf).trans (le_add_right ?_)
    rw [hA, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul zero_le_two]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · push Not at hcase
    refine le_add_left ?_
    set b := σ ^ (3 / 4 : ℝ) with hb
    have hb0 : 0 < b := Real.rpow_pos_of_pos h0 _
    have h2 : σ ^ (1 / 2 : ℝ) ≤ a := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq ha0]; exact Real.sqrt_le_sqrt hcase.le
    have hba : b ≤ a := (Real.rpow_le_rpow_of_exponent_ge h0 hσ1.le (by norm_num)).trans h2
    have h3 : Real.log (1 / σ) / 4 ≤ Real.log (a / b) := by
      rw [Real.log_div (hb0.trans_le hba).ne' hb0.ne', hb, Real.log_rpow h0, one_div, Real.log_inv]
      have := Real.log_le_log (Real.rpow_pos_of_pos h0 _) h2
      rw [Real.log_rpow h0] at this
      linarith
    refine (hyp_interp μ hf ha' h1 hb0 hba).trans ?_
    rw [hA, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) hℓ]
    nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg a), sq_nonneg a]

end Hyp

/-- the dyadic interval -/
def dy (k : ℕ) : Set ℝ := Ioc ((2 : ℝ) ^ (-((k : ℝ) + 1))) ((2 : ℝ) ^ (-(k : ℝ)))

theorem two_rpow_succ (k : ℕ) : (2 : ℝ) ^ (-(k : ℝ)) = 2 * (2 : ℝ) ^ (-((k : ℝ) + 1)) := by
  rw [neg_add, Real.rpow_add two_pos, Real.rpow_neg_one]; ring

theorem volume_dy (k : ℕ) : volume (dy k) = ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) + 1))) := by
  rw [dy, Real.volume_Ioc, two_rpow_succ]; congr 1; ring

/-- `∫ dσ/σ ≤ 1` over a dyadic interval. -/
theorem lint_dy_inv {C₀ : ℝ} (hC : 0 ≤ C₀) (k : ℕ) (t : ℝ≥0∞) : ∫⁻ σ in dy k, ENNReal.ofReal (C₀ / σ) * t ≤ ENNReal.ofReal C₀ * t := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-((k : ℝ) + 1)) := Real.rpow_pos_of_pos two_pos _
  calc ∫⁻ σ in dy k, ENNReal.ofReal (C₀ / σ) * t ≤ ∫⁻ _ in dy k, ENNReal.ofReal (C₀ / (2 : ℝ) ^ (-((k : ℝ) + 1))) * t := by
        refine setLIntegral_mono' measurableSet_Ioc fun σ hσ => mul_le_mul_left (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hC h2 hσ.1.le)) _
    _ = ENNReal.ofReal C₀ * t := by
        rw [setLIntegral_const, volume_dy, mul_right_comm, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ h2.ne']

variable {Y : Type} [MeasurableSpace Y] (ν : Measure Y) {X : Type w} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {m : X → ℝ × Y → ℝ} {C₀ : ℝ} {t : ℝ≥0∞} {s : Set ℝ} {k : ℕ}

/-- One scale, without the logarithm. -/
theorem scale_le (hC : 0 ≤ C₀) (hm : ∀ q, MemLp (fun x => m x q) 2 μ) (hE : ∀ σ ∈ s, σ ∈ dy k → ∫⁻ y, ∫⁻ x, ENNReal.ofReal (m x (σ, y) ^ 2) ∂μ ∂ν ≤ ENNReal.ofReal (C₀ / σ) * t)
    (hs : ∀ σ ∉ s, ∀ y x, m x (σ, y) = 0) :
    ∫⁻ σ in dy k, ∫⁻ y, hypInt μ (fun x => m x (σ, y)) ∂ν ≤ 2 * (ENNReal.ofReal C₀ * t) := by
  refine le_trans (setLIntegral_mono' measurableSet_Ioc (g := fun σ => 2 * (ENNReal.ofReal (C₀ / σ) * t)) fun σ hσ => ?_) ?_
  · by_cases h : σ ∈ s
    · refine (lintegral_mono fun y => hyp_le_two μ (hm (σ, y))).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
      exact mul_le_mul_right (hE σ h hσ) _
    · have : ∀ y, hypInt μ (fun x => m x (σ, y)) = 0 := fun y => hyp_zero μ (ae_of_all _ fun x => hs σ h y x)
      simp [this]
  · rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    exact mul_le_mul_right (lint_dy_inv hC k t) _

/-- One scale, with the gain `1/k`. -/
theorem scale_le_log (hC : 0 ≤ C₀) (hk : 1 ≤ k) (hm : ∀ q, MemLp (fun x => m x q) 2 μ)
    (hE : ∀ σ ∈ s, σ ∈ dy k → ∫⁻ y, ∫⁻ x, ENNReal.ofReal (m x (σ, y) ^ 2) ∂μ ∂ν ≤ ENNReal.ofReal (C₀ / σ) * t)
    (hs : ∀ σ ∉ s, ∀ y x, m x (σ, y) = 0) {D : Set Y} (hD : MeasurableSet D) (hsD : ∀ σ, ∀ y ∉ D, ∀ x, m x (σ, y) = 0) {B' : ℝ} (hB0 : 0 ≤ B') (hB : B' * (2 : ℝ) ^ (-(k : ℝ) / 4) ≤ 1)
    (h1 : ∀ σ ∈ s, ∀ y, eLpNorm (fun x => m x (σ, y)) 1 μ ≤ ENNReal.ofReal (B' * σ)) :
    ∫⁻ σ in dy k, ∫⁻ y, hypInt μ (fun x => m x (σ, y)) ∂ν ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ (-(k : ℝ))) * ν D + ENNReal.ofReal (12 / k) * (ENNReal.ofReal C₀ * t) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h2k : (2 : ℝ) ^ (-(k : ℝ)) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one, one_div]]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (by exact_mod_cast hk))
  have hpt : ∀ σ ∈ dy k, ∫⁻ y, hypInt μ (fun x => m x (σ, y)) ∂ν ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ (-(k : ℝ))) * ν D + ENNReal.ofReal (12 / k) * (ENNReal.ofReal (C₀ / σ) * t) := by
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
      have hL1 : ∀ y, eLpNorm (fun x => m x (σ, y)) 1 μ ≤ ENNReal.ofReal (σ ^ (3 / 4 : ℝ)) := fun y => by
        refine (h1 σ h y).trans (ENNReal.ofReal_le_ofReal ?_)
        have e1 : σ = σ ^ (1 / 4 : ℝ) * σ ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add h0]; norm_num
        have e2 : σ ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (-(k : ℝ) / 4) := by
          refine (Real.rpow_le_rpow h0.le hσ.2 (by norm_num)).trans_eq ?_
          rw [← Real.rpow_mul zero_le_two]; congr 1; ring
        calc B' * σ = B' * σ ^ (1 / 4 : ℝ) * σ ^ (3 / 4 : ℝ) := by rw [mul_assoc, ← e1]
          _ ≤ 1 * σ ^ (3 / 4 : ℝ) := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left e2 hB0).trans hB) (Real.rpow_nonneg h0.le _)
          _ = _ := one_mul _
      have hy : ∀ y, hypInt μ (fun x => m x (σ, y)) ≤ D.indicator (fun _ => ENNReal.ofReal (2 * (2 : ℝ) ^ (-(k : ℝ)))) y +
          ENNReal.ofReal (12 / k) * ∫⁻ x, ENNReal.ofReal (m x (σ, y) ^ 2) ∂μ := fun y => by
        by_cases hy : y ∈ D
        · rw [indicator_of_mem hy]
          refine (hyp_le_log μ (hm (σ, y)) h0 hσ1 (hL1 y)).trans (add_le_add (ENNReal.ofReal_le_ofReal (by linarith [hσ.2])) (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _))
          rw [div_le_div_iff₀ hℓ hk0]; nlinarith
        · rw [hyp_zero μ (ae_of_all _ fun x => hsD σ y hy x)]; exact zero_le
      refine (lintegral_mono hy).trans ?_
      rw [lintegral_add_left (measurable_const.indicator hD), lintegral_indicator_const hD, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact add_le_add le_rfl (mul_le_mul_right (hE σ h hσ) _)
    · have : ∀ y, hypInt μ (fun x => m x (σ, y)) = 0 := fun y => hyp_zero μ (ae_of_all _ fun x => hs σ h y x)
      simp [this]
  refine (setLIntegral_mono' measurableSet_Ioc hpt).trans ?_
  rw [lintegral_add_left measurable_const, setLIntegral_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine add_le_add (mul_le_of_le_one_right' ?_) (mul_le_mul_right (lint_dy_inv hC k t) _)
  refine (measure_mono (Ioc_subset_Ioc_left (Real.rpow_nonneg zero_le_two _))).trans ?_
  rw [Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (h2k.trans (by norm_num))

end NonposCharge.Proofs.Mean
