import NonposCharge.Defs.S03
import HigherDimLQGMetric.DGZ.FieldTails

/-!
# Lemma 3.7 (`lem:margins`): parameters

`chi_le_mul_sqrt`: `χ ≤ ξ √(2d)` for every `ξ > 0`, without a condition on the sign of `q`. The rest is arithmetic.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ} [NeZero d]

/-- The median of `T_n` is at least `2^{-ξAn}` for large `n`, if `A > √(2d)`. -/
theorem eventually_le_medT (hd : 3 ≤ d) {K : NoiseKernel d} {ξ : ℝ} (hξ : 0 < ξ) {A : ℝ} (hA : Real.sqrt (2 * d) < A)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-(ξ * (A * (n * Real.log 2)))) ≤ S.medT ξ n := by
  have := S.isProbabilityMeasure
  have hd0 : 0 < d := by omega
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨C, hC, htail⟩ := exists_sup_cbox_tail (d := d) K.2 hA (R := 2) zero_le_two
  have hlim : Tendsto (fun n : ℕ => C * Real.exp (-(n * Real.log 2) / C)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (Real.log 2 / C)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (div_pos hlog hC)
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul C
    rw [mul_zero] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp_apply]
    congr 2; ring
  filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn
  have hband := S.band_le (s := 0) (t := n) n.cast_nonneg
  have hr : (2 : ℝ) ^ (-(0 : ℝ)) = 1 := by simp
  have hl : Real.log ((2 : ℝ) ^ (-(0 : ℝ)) / (2 : ℝ) ^ (-(n : ℝ))) = n * Real.log 2 := by
    rw [← Real.rpow_sub two_pos, Real.log_rpow two_pos]; ring
  have hbad := htail S.whiteNoise (Real.rpow_pos_of_pos two_pos (-(n : ℝ)))
    (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg n.cast_nonneg)) hband 0
  rw [hl, hr, mul_one] at hbad
  have hm : Measurable fun ω => (S.T ξ n ω).toReal := (S.measurable_T ξ n).ennreal_toReal
  have : IsProbabilityMeasure (P.map fun ω => (S.T ξ n ω).toReal) := inferInstance
  have hq : ENNReal.ofReal (1 / 2) ≤ (P.map fun ω => (S.T ξ n ω).toReal) (Iic (S.medT ξ n)) :=
    (LQGMetric.le_measure_Iic_iff_lowerQuantile_le (by simp) (by
      rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by norm_num))).2 le_rfl
  rw [Measure.map_apply hm measurableSet_Iic] at hq
  have hlt := (hbad.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hn)).trans_le hq
  obtain ⟨ω, hω, hgood⟩ := not_subset.1 fun h => (measure_mono h).not_gt hlt
  refine le_trans ?_ (show (S.T ξ n ω).toReal ≤ S.medT ξ n from hω)
  rw [S.toReal_T ξ n ω]
  have h := exp_mul_le_acrossDist (ξ := ξ) (c := 0) (r₁ := 2) (r₂ := 1) hd0 (S.sharp n ω).continuous zero_le_one
    one_lt_two (m := -(ξ * (A * (n * Real.log 2)))) fun z hz => by
      have h1 : |S.H 0 n z ω| ≤ A * (n * Real.log 2) := not_lt.1 fun h => hgood ⟨z, hz.1, h⟩
      have h2 := (abs_le.1 h1).1
      change _ ≤ ξ * S.H 0 n z ω
      nlinarith
  refine le_trans (le_of_eq ?_) h
  ring

/-- `χ ≤ ξ √(2d)`, that is `q ≥ 1/ξ - √(2d)`; no hypothesis on the sign of `q`. -/
theorem chi_le_mul_sqrt (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) :
    chi K ξ ≤ ξ * Real.sqrt (2 * d) := by
  obtain ⟨Ω, _, P, ⟨S⟩⟩ := Setup.exists_probabilitySpace (by omega : 1 ≤ d) K
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have key : ∀ A : ℝ, Real.sqrt (2 * d) < A → chi K ξ ≤ ξ * A := fun A hA => by
    refine le_of_tendsto (S.tendsto_medT hd hξ) ?_
    filter_upwards [eventually_le_medT hd hξ hA S, eventually_gt_atTop 0] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have h1 := Real.log_le_log (Real.exp_pos _) hn
    rw [Real.log_exp] at h1
    have h2 : -(ξ * A * n) ≤ Real.logb 2 (S.medT ξ n) := by
      rw [Real.logb, le_div_iff₀ hlog]; linarith
    rw [one_div, ← div_eq_inv_mul, neg_le, le_div_iff₀ hn']
    linarith
  have h : chi K ξ / ξ ≤ Real.sqrt (2 * d) := le_of_forall_gt_imp_ge_of_dense fun A hA => by
    rw [div_le_iff₀ hξ, mul_comm]; exact key A hA
  rwa [div_le_iff₀ hξ, mul_comm] at h

/-- **Lemma 3.7** (`lem:margins`). -/
theorem parameter_margins (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) :
    ξ⁻¹ - Real.sqrt (2 * d) ≤ charge K ξ ∧ 1 / Real.sqrt (2 * d) ≤ ξ ∧
    (0 < betaPar d ξ ∧ betaPar d ξ < Real.sqrt (2 * d)) ∧ alphaPar K ξ < 0 ∧ 1 ≤ chi K ξ ∧
    1 / 2 ≤ ξ * (charge K ξ + betaPar d ξ) ∧ 1 / 4 ≤ ξ * (alphaPar K ξ + betaPar d ξ) ∧
    ξ * (charge K ξ - alphaPar K ξ) = 1 / 4 ∧ 1 + ξ * alphaPar K ξ - ξ * charge K ξ = 3 / 4 ∧
    ∀ u : ℝ, 0 < u → u ≤ 4 * pPar ξ →
      31 / 64 * u ≤ u * ξ * (charge K ξ + betaPar d ξ) - 1 / 2 * u ^ 2 * ξ ^ 2 := by
  have hchi : 1 - ξ * charge K ξ ≤ ξ * Real.sqrt (2 * d) := chi_le_mul_sqrt hd K hξ
  have hβ : ξ * betaPar d ξ = ξ * Real.sqrt (2 * d) - 1 / 2 := by unfold betaPar; field_simp
  have hα : ξ * alphaPar K ξ = ξ * charge K ξ - 1 / 4 := by unfold alphaPar; field_simp
  have hp : pPar ξ * ξ ^ 2 ≤ 1 / 128 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg ξ)).trans (le_of_eq ?_)
    field_simp
  have hξq : ξ * charge K ξ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hξ.le hq
  have hs : 0 < Real.sqrt (2 * d) := Real.sqrt_pos.2 (by
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity)
  have h1 : 1 / 2 ≤ ξ * (charge K ξ + betaPar d ξ) := by rw [mul_add, hβ]; linarith
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_, h1, ?_, ?_, ?_, fun u hu hu4 => ?_⟩
  · refine le_of_mul_le_mul_left ?_ hξ
    rw [mul_sub, mul_inv_cancel₀ hξ.ne']; linarith
  · rw [div_le_iff₀ hs]; linarith
  · refine pos_of_mul_pos_right (a := ξ) ?_ hξ.le
    rw [hβ]; linarith
  · exact lt_of_mul_lt_mul_left (by rw [hβ]; linarith) hξ.le
  · exact neg_of_mul_neg_right (a := ξ) (by rw [hα]; linarith) hξ.le
  · unfold chi; linarith
  · rw [mul_add, hα, hβ]; linarith
  · rw [mul_sub, hα]; ring
  · rw [hα]; ring
  · have h2 : u * ξ ^ 2 ≤ 1 / 32 := by nlinarith [mul_le_mul_of_nonneg_right hu4 (sq_nonneg ξ)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hu.le, mul_le_mul_of_nonneg_left h2 hu.le]

end NonposCharge.Proofs
