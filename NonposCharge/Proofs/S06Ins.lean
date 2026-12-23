import NonposCharge.Defs.S05
import NonposCharge.Proofs.S02BandCov

/-!
# Lemma 6.1 (`lem:insertlog`): the covariance near the inserted point
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

theorem log_two_le_log_nat (m : ℕ) : Real.log 2 ≤ Real.log ((m : ℝ) + 2) :=
  Real.log_le_log two_pos (by linarith [m.cast_nonneg (α := ℝ)])

/-- A polynomial grows at most like a power of `m + 2`. -/
theorem exists_log_eval_le (p : Polynomial ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < p.eval (m : ℝ) → Real.log (p.eval (m : ℝ)) ≤ C * Real.log ((m : ℝ) + 2) := by
  set A : ℝ := ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i| with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlA : 0 ≤ Real.log (A + 1) := Real.log_nonneg (by linarith)
  refine ⟨Real.log (A + 1) / Real.log 2 + p.natDegree + 1, by positivity, fun m hm => ?_⟩
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have hle : p.eval (m : ℝ) ≤ (A + 1) * ((m : ℝ) + 2) ^ p.natDegree := by
    calc p.eval (m : ℝ) = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (m : ℝ) ^ i :=
          Polynomial.eval_eq_sum_range _
      _ ≤ ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i| * ((m : ℝ) + 2) ^ p.natDegree := by
          refine Finset.sum_le_sum fun i hi => mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _)
          exact (pow_le_pow_left₀ hm0 (by linarith) i).trans
            (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
      _ = A * ((m : ℝ) + 2) ^ p.natDegree := by rw [hA, Finset.sum_mul]
      _ ≤ _ := by gcongr; linarith
  have h1 := Real.log_le_log hm hle
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
  have h2 := log_two_le_log_nat m
  have h3 : Real.log (A + 1) ≤ Real.log (A + 1) / Real.log 2 * Real.log ((m : ℝ) + 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    exact mul_le_mul_of_nonneg_left h2 hlA
  nlinarith

variable {d : ℕ} [NeZero d]

/-- **Lemma 6.1** (`lem:insertlog`). -/
theorem insertion_log_lower (hd : 3 ≤ d) (K : NoiseKernel d) (P₁ : Polynomial ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (m : ℕ) (t : ℝ≥0),
      (m : ℝ≥0) ≤ t → ∀ y z : Space d, ‖y - z‖ ≤ P₁.eval (m : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) →
        m * Real.log 2 - C * Real.log ((m : ℝ) + 2) ≤ S.bandCov 0 t y z := by
  obtain ⟨C₀, hC₀, hcov⟩ := band_covariance_log hd K
  obtain ⟨C₁, hC₁, hpol⟩ := exists_log_eval_le P₁
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C₀ / Real.log 2 + C₁, by positivity, fun {Ω} _ {P} S m t hmt y z hyz => ?_⟩
  have hmt' : (m : ℝ) ≤ t := by exact_mod_cast hmt
  have hl : Real.log 2 ≤ Real.log ((m : ℝ) + 2) := log_two_le_log_nat m
  have hC0 : C₀ ≤ C₀ / Real.log 2 * Real.log ((m : ℝ) + 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    exact mul_le_mul_of_nonneg_left hl hC₀.le
  have hC1 : 0 ≤ C₁ * Real.log ((m : ℝ) + 2) := mul_nonneg hC₁.le (hl2.le.trans hl)
  have hnn : ∀ {r : ℝ}, 0 ≤ r → 0 ≤ S.bandCov 0 r y z := fun hr => by
    rw [bandCov_eq_covInt S hr]
    exact covInt_nonneg K _ (scale_pos _) (scale_le hr)
  rw [add_mul]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have := hnn t.coe_nonneg
    simp only [Nat.cast_zero, zero_mul, zero_add] at *
    linarith
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmono : S.bandCov 0 m y z ≤ S.bandCov 0 t y z := by
    rcases hmt'.eq_or_lt with h | h
    · rw [h]
    · exact (((band_covariance hd K).2 S hm' y z).2.2.2.2 h).2
  have h2m : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℝ)) := scale_pos _
  -- the bound for the logarithm of the distance
  have hlog : 0 < ‖y - z‖ → Real.log ‖y - z‖ ≤ C₁ * Real.log ((m : ℝ) + 2) - m * Real.log 2 := fun h0 => by
    have hp : 0 < P₁.eval (m : ℝ) := pos_of_mul_pos_left (h0.trans_le hyz) h2m.le
    have h1 := Real.log_le_log h0 hyz
    rw [Real.log_mul hp.ne' h2m.ne', Real.log_rpow two_pos] at h1
    linarith [hpol m hp]
  rcases le_or_gt ‖y - z‖ 1 with h1 | h1
  · have h := (abs_le.1 (hcov S hm' y z (by simpa using h1))).1
    refine le_trans ?_ hmono
    split_ifs at h with hyz'
    · linarith
    · have h0 : 0 < ‖y - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hyz')
      have h3 : m * Real.log 2 - C₁ * Real.log ((m : ℝ) + 2) ≤
          min ((m : ℝ) - 0) (Real.logb 2 ((2 : ℝ) ^ (-(0 : ℝ)) / ‖y - z‖)) * Real.log 2 := by
        rw [min_mul_of_nonneg _ _ hl2.le]
        refine le_min (by linarith) ?_
        rw [neg_zero, Real.rpow_zero, Real.logb, div_mul_cancel₀ _ hl2.ne', one_div, Real.log_inv]
        linarith [hlog h0]
      linarith
  · have := hlog (one_pos.trans h1)
    have := Real.log_pos h1
    linarith [hnn t.coe_nonneg]

end NonposCharge.Proofs
