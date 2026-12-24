import SubcriticalLimit.SkelDef
import NonposCharge.Proofs.S03Rat

/-!
# The tail of `dS n z` up to a fixed index

* `band_moment`: for every `u > 0` there is `C` with `E exp(u sup_{|y| ≤ R} |H_{s,t}(z + 2^{-s} y)|) ≤ exp(C (t - s + 1))`: scaling moves the band `(2^{-t}, 2^{-s})` to `(2^{-(t-s)}, 1)`.
* `dS_tail`: `P(dS_J > v) ≤ (J + 1) exp(C (J + 2) - u v)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox)
open SubcriticalLimit.Skel
open scoped NNReal ENNReal

namespace SubcriticalLimit.A09

variable {d : ℕ} [NeZero d]

/-- one band, scaled to unit size -/
theorem band_tail (K : NoiseKernel d) {R u : ℝ} (hR : 0 ≤ R) (hu : 0 < u) : ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (s t : ℝ), s ≤ t → ∀ (z : Space d) (v : ℝ),
      P {ω | ∃ x ∈ cbox z (R * (2 : ℝ) ^ (-s)), v < |S.H s t x ω|} ≤ ENNReal.ofReal (Real.exp (C * (t - s + 1) - u * v)) := by
  obtain ⟨C, hC, h⟩ := sharp_field_exp_sup_abs K.2 hR hu
  refine ⟨C, hC, fun {Ω _ P} S s t hst z v => ?_⟩
  have := S.isProbabilityMeasure
  have hr : (0 : ℝ) < (2 : ℝ) ^ (-s) := Real.rpow_pos_of_pos two_pos _
  have hb := (S.band_le hst).comp_sim K.2 (LinearIsometryEquiv.refl ℝ (Space d)) z hr (Real.rpow_pos_of_pos two_pos _)
  have ea : (2 : ℝ) ^ (-t) / (2 : ℝ) ^ (-s) = (2 : ℝ) ^ (-(t - s)) := by rw [← Real.rpow_sub two_pos]; congr 1; ring
  rw [div_self hr.ne', ea] at hb
  have hW := S.whiteNoise.comp_simL2 (LinearIsometryEquiv.refl ℝ (Space d)) z hr
  obtain ⟨hint, hle⟩ := h hW (Real.rpow_pos_of_pos two_pos _) (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)) hb 0
  set f : Ω → ℝ := fun ω => ⨆ y : HigherDimLFPP.Osc.box (0 : Space d) R, |S.H s t (z + (2 : ℝ) ^ (-s) • (LinearIsometryEquiv.refl ℝ (Space d)) y) ω| with hf
  have hsub : {ω | ∃ x ∈ cbox z (R * (2 : ℝ) ^ (-s)), v < |S.H s t x ω|} ⊆ {ω | Real.exp (u * v) ≤ Real.exp (u * f ω)} := by
    rintro ω ⟨x, hx, hv⟩
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hv.le.trans ?_) hu.le)
    have hcont : Continuous fun y : Space d => |S.H s t (z + (2 : ℝ) ^ (-s) • (LinearIsometryEquiv.refl ℝ (Space d)) y) ω| := (hb.continuous ω).abs
    have hbdd : BddAbove (range fun y : HigherDimLFPP.Osc.box (0 : Space d) R => |S.H s t (z + (2 : ℝ) ^ (-s) • (LinearIsometryEquiv.refl ℝ (Space d)) y) ω|) := by
      refine ((HigherDimLFPP.Osc.isCompact_box (0 : Space d) R).image hcont).bddAbove.mono ?_
      rintro _ ⟨y, rfl⟩
      exact ⟨y, y.2, rfl⟩
    have hy : ((2 : ℝ) ^ (-s))⁻¹ • (x - z) ∈ HigherDimLFPP.Osc.box (0 : Space d) R := fun i => by
      have h1 := hx i
      change |((2 : ℝ) ^ (-s))⁻¹ * (x i - z i) - 0| ≤ R
      rwa [sub_zero, abs_mul, abs_inv, abs_of_pos hr, inv_mul_le_iff₀ hr, mul_comm]
    have h2 := le_ciSup hbdd ⟨_, hy⟩
    have h3 : z + (2 : ℝ) ^ (-s) • (LinearIsometryEquiv.refl ℝ (Space d)) (((2 : ℝ) ^ (-s))⁻¹ • (x - z)) = x := by
      rw [LinearIsometryEquiv.coe_refl, id, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
    simp only [h3] at h2
    exact h2
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := P) (ae_of_all _ fun ω => (Real.exp_pos (u * f ω)).le) hint (Real.exp (u * v))
  have hlog : Real.log (1 / (2 : ℝ) ^ (-(t - s))) + 1 ≤ t - s + 1 := by
    have h1 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (two_pos (α := ℝ)); linarith
    rw [one_div, Real.log_inv, Real.log_rpow two_pos]
    nlinarith
  have h4 : P.real {ω | Real.exp (u * v) ≤ Real.exp (u * f ω)} ≤ Real.exp (C * (t - s + 1) - u * v) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact hM.trans (hle.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hlog hC.le)))
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal h4

/-- **The tail of `dS`** up to the index `J`, for every exponential order `u`. -/
theorem dS_tail (K : NoiseKernel d) {u : ℝ} (hu : 0 < u) : ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (J n : ℕ) (z : Space d) (v : ℝ), 0 ≤ v →
      P {ω | ENNReal.ofReal v < dS S J n z ω} ≤ ENNReal.ofReal ((J + 1) * Real.exp (C * (J + 2) - u * v)) := by
  obtain ⟨C, hC, h⟩ := band_tail K (R := 6) (by norm_num) hu
  refine ⟨C, hC, fun {Ω _ P} S J n z v hv => ?_⟩
  have h0 : 0 ≤ (n : ℝ) / Real.log 2 := div_nonneg n.cast_nonneg (Real.log_nonneg one_le_two)
  have h1 : ∀ i : ℕ, (n : ℝ) / Real.log 2 ≤ ((lam n + i : ℕ) : ℝ) := fun i => (le_lam n).trans (by exact_mod_cast Nat.le_add_right _ _)
  have he : (2 : ℝ) ^ (-((n : ℝ) / Real.log 2)) = Real.exp (-n) := by
    rw [Real.rpow_def_of_pos two_pos]
    congr 1
    have := (Real.log_pos one_lt_two).ne'
    field_simp
  have hsub : P {ω | ENNReal.ofReal v < dS S J n z ω} ≤
      P (⋃ i ∈ Finset.range (J + 1), {ω | ∃ x ∈ cbox z (6 * (2 : ℝ) ^ (-((n : ℝ) / Real.log 2))), v < |S.H ((n : ℝ) / Real.log 2) ((lam n + i : ℕ) : ℝ) x ω|}) := by
    refine measure_mono_ae ?_
    filter_upwards [ae_all_iff.2 fun i => ae_band_add S h0 (h1 i)] with ω hω hlt
    change ENNReal.ofReal v < dS S J n z ω at hlt
    simp only [dS, lt_iSup_iff] at hlt
    obtain ⟨i, hi, x, hx, hlt⟩ := hlt
    refine mem_iUnion₂.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi), x, by rwa [he], ?_⟩
    rw [hω i x, Mx.Ht, add_sub_cancel_left] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hv).1 hlt
  refine hsub.trans ((measure_biUnion_finset_le _ _).trans ?_)
  have h2 : ∀ i ∈ Finset.range (J + 1), P {ω | ∃ x ∈ cbox z (6 * (2 : ℝ) ^ (-((n : ℝ) / Real.log 2))), v < |S.H ((n : ℝ) / Real.log 2) ((lam n + i : ℕ) : ℝ) x ω|} ≤
      ENNReal.ofReal (Real.exp (C * (J + 2) - u * v)) := fun i hi => by
    refine (h S _ _ (h1 i) z v).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    have h3 := lam_lt n
    have h4 : (i : ℝ) ≤ J := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h5 : ((lam n + i : ℕ) : ℝ) - n / Real.log 2 + 1 ≤ J + 2 := by push_cast; linarith
    linarith [mul_le_mul_of_nonneg_left h5 hC.le]
  refine (Finset.sum_le_sum h2).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by push_cast; exact le_rfl)

end SubcriticalLimit.A09
