import NonposCharge.Proofs.S06Ins
import NonposCharge.Proofs.S02IndScale
import NonposCharge.Proofs.S16ShaPiece
import PositiveQMetric.Prelim.E21LocalMomentAll

/-!
# Proposition 16.20 (`prop:insert`): suprema over balls of radius `P(j) 2^{-j}`

`locSup_moment` is (`eq:supHlocal`) for `H_j`; `locSup_fine_moment` is the bound for `H_{j,t}`, `t - j ≤ 1`. Polynomial factors are absorbed in `2^{εj}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S16Ins

/-! ### Numbers -/

/-- `C log(j+2) ≤ ε j log 2 + C'` for all `j`. -/
theorem exists_log_le {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, A * Real.log ((j : ℝ) + 2) ≤ ε * j * Real.log 2 + C := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  set η := ε * Real.log 2 / (A + 1) with hη
  have hη0 : 0 < η := by positivity
  refine ⟨A * (2 * η + |Real.log η|) + 1, by positivity, fun j => ?_⟩
  have hj : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have h1 := Real.log_le_sub_one_of_pos (mul_pos hη0 hj)
  rw [Real.log_mul hη0.ne' hj.ne'] at h1
  have h2 := neg_abs_le (Real.log η)
  have h3 : A * Real.log ((j : ℝ) + 2) ≤ A * (η * j + (2 * η + |Real.log η|)) := mul_le_mul_of_nonneg_left (by linarith) hA
  have h4 : A * (η * j) ≤ ε * j * Real.log 2 := by
    have e : (A + 1) * η = ε * Real.log 2 := by rw [hη]; field_simp
    calc A * (η * j) ≤ (A + 1) * (η * j) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ((A + 1) * η) * j := by ring
      _ = _ := by rw [e]; ring
  linarith

/-- A polynomial is at most `C 2^{εj}` at all `j ∈ ℕ₀`. -/
theorem exists_poly_bound (p : Polynomial ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, p.eval (j : ℝ) ≤ C * (2 : ℝ) ^ (ε * (j : ℝ)) := by
  obtain ⟨m, hm⟩ := Sha.exists_poly_le p hε one_pos
  refine ⟨1 + ∑ i ∈ Finset.range m, |p.eval (i : ℝ)|, by positivity, fun j => ?_⟩
  have h1 : 1 ≤ (2 : ℝ) ^ (ε * (j : ℝ)) := Real.one_le_rpow one_le_two (by positivity)
  have hs : 0 ≤ ∑ i ∈ Finset.range m, |p.eval (i : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rcases le_or_gt m j with h | h
  · refine (hm j h).trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  · have h2 := Finset.single_le_sum (f := fun i : ℕ => |p.eval (i : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 h)
    have h3 := le_abs_self (p.eval (j : ℝ))
    calc p.eval (j : ℝ) ≤ (1 + ∑ i ∈ Finset.range m, |p.eval (i : ℝ)|) * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by linarith)

/-! ### Local suprema -/

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

/-- `sup H_{s,t}` over the closed ball of radius `r` at `w`. -/
def locSup {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (r s t : ℝ) (w : Space d) (ω : Ω) : ℝ :=
  ⨆ z : Metric.closedBall w r, S.H s t z ω

theorem le_locSup {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {r s t : ℝ} (hst : s ≤ t) {w z : Space d} (hz : z ∈ Metric.closedBall w r)
    (ω : Ω) : S.H s t z ω ≤ locSup S r s t w ω := by
  have hbdd : BddAbove (range fun z : Metric.closedBall w r => S.H s t z ω) := by
    refine (((isCompact_closedBall w r).image (S.continuous_H hst ω)).bddAbove).mono ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨z, z.2, rfl⟩
  exact le_ciSup hbdd ⟨z, hz⟩

/-- (`eq:supHlocal`), with the polynomial factor absorbed in `2^{εj}`. -/
theorem locSup_moment (K : NoiseKernel d) (p : Polynomial ℝ) (hp : ∀ j : ℕ, 1 ≤ p.eval (j : ℝ)) {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (w : Space d) (j : ℕ),
      AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (u * locSup S (p.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ))) 0 j w ω))) P ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp (u * locSup S (p.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ))) 0 j w ω)) ∂P ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ ((u ^ 2 / 2 + ε) * (j : ℝ))) := by
  obtain ⟨C, hC, h⟩ := sharp_field_enlarged_exp_sup K.2 zero_le_one hu
  obtain ⟨C₁, hC₁, hlog⟩ := exists_log_eval_le p
  obtain ⟨C₂, hC₂, hlin⟩ := exists_log_le (mul_pos hC hC₁).le hε
  refine ⟨Real.exp (C₂ + C), Real.exp_pos _, fun {Ω _ P} S w j => ?_⟩
  have hb := S.band_le (s := 0) (t := j) j.cast_nonneg
  rw [neg_zero, Real.rpow_zero] at hb
  have hr : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have hpj := hp j
  obtain ⟨hint, hle⟩ := h S.whiteNoise (scale_pos (-(j : ℝ))) (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by simp))
    (le_mul_of_one_le_left hr.le hpj) hb w
  rw [one_mul] at hint hle
  refine ⟨hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal, ?_⟩
  unfold locSup
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal (hle.trans ?_)
  rw [Real.rpow_def_of_pos two_pos (_ * _), ← Real.exp_add, mul_div_cancel_right₀ _ hr.ne', one_div, Real.log_inv, Real.log_rpow two_pos]
  refine Real.exp_le_exp.2 ?_
  have h1 := mul_le_mul_of_nonneg_left (hlog j (by linarith)) hC.le
  have h2 := hlin j
  linarith

/-- The supremum of `H_{j,t}`, `j ≤ t ≤ j+1`, over the ball of radius `P(j) 2^{-j}`. -/
theorem locSup_fine_moment (K : NoiseKernel d) (p : Polynomial ℝ) (hp : ∀ j : ℕ, 1 ≤ p.eval (j : ℝ)) {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (w : Space d) (j : ℕ) (t : ℝ), (j : ℝ) ≤ t → t ≤ j + 1 →
      AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (u * locSup S (p.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ))) j t w ω))) P ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp (u * locSup S (p.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ))) j t w ω)) ∂P ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ (ε * (j : ℝ))) := by
  obtain ⟨C, hC, h⟩ := sharp_field_enlarged_exp_sup K.2 zero_le_one hu
  obtain ⟨C₁, hC₁, hlog⟩ := exists_log_eval_le p
  obtain ⟨C₂, hC₂, hlin⟩ := exists_log_le (mul_pos hC hC₁).le hε
  refine ⟨Real.exp (C₂ + 2 * C + u ^ 2), Real.exp_pos _, fun {Ω _ P} S w j t hjt htj => ?_⟩
  have := S.isProbabilityMeasure
  have hr : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have hpj := hp j
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl1 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (two_pos (α := ℝ)); linarith
  rcases hjt.eq_or_lt with rfl | hlt
  · have hne : Nonempty (Metric.closedBall w (p.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)))) := ⟨⟨w, Metric.mem_closedBall_self (by positivity)⟩⟩
    have h0 : ∀ ω, locSup S (p.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ))) j j w ω = 0 := fun ω => by
      unfold locSup; simp only [S.band_self]; exact ciSup_const
    simp only [h0, mul_zero, Real.exp_zero, ENNReal.ofReal_one]
    refine ⟨aemeasurable_const, ?_⟩
    rw [lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) (Real.one_le_rpow one_le_two (by positivity))
  have hb := isBandVersion_sim S (j : ℝ) w (LinearIsometryEquiv.refl ℝ (Space d)) hlt
  rw [sub_self, neg_zero, Real.rpow_zero] at hb
  have ha1 : (2 : ℝ) ^ (-(t - j)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
  obtain ⟨hint, hle⟩ := h (S.whiteNoise.comp_linearIsometryEquiv (noiseSim (j : ℝ) w (LinearIsometryEquiv.refl ℝ (Space d)))) (scale_pos (-(t - j))) ha1
    (ha1.trans hpj) hb 0
  have e : ∀ ω, (⨆ z : Metric.closedBall (0 : Space d) (1 * p.eval (j : ℝ)), S.H j t (w + (2 : ℝ) ^ (-(j : ℝ)) • LinearIsometryEquiv.refl ℝ (Space d) z) ω) =
      locSup S (p.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ))) j t w ω := fun ω => by
    refine Function.Surjective.iSup_congr (fun z => ⟨w + (2 : ℝ) ^ (-(j : ℝ)) • (z : Space d), ?_⟩) (fun y => ?_) fun z => rfl
    · have hz : ‖(z : Space d)‖ ≤ p.eval (j : ℝ) := (mem_closedBall_zero_iff.1 z.2).trans_eq (one_mul _)
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le, mul_comm]
      exact mul_le_mul_of_nonneg_right hz hr.le
    · have hy := mem_closedBall_iff_norm.1 y.2
      refine ⟨⟨((2 : ℝ) ^ (-(j : ℝ)))⁻¹ • ((y : Space d) - w), ?_⟩, Subtype.ext ?_⟩
      · rw [mem_closedBall_zero_iff, one_mul, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr]
        exact hy.trans_eq (mul_comm _ _)
      · simp only [smul_inv_smul₀ hr.ne', add_sub_cancel]
  simp only [e] at hint hle
  refine ⟨hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal (hle.trans ?_)
  have ha0 : (0 : ℝ) < (2 : ℝ) ^ (-(t - j)) := Real.rpow_pos_of_pos two_pos _
  rw [Real.rpow_def_of_pos two_pos (ε * _), ← Real.exp_add, Real.log_div (by linarith) ha0.ne', one_div, Real.log_inv, Real.log_rpow two_pos]
  refine Real.exp_le_exp.2 ?_
  have h1 := mul_le_mul_of_nonneg_left (hlog j (by linarith)) hC.le
  have h2 := hlin j
  have h3 : (t - j) * Real.log 2 ≤ 1 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 hC.le
  have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg u)
  nlinarith [sq_nonneg u]

end NonposCharge.Proofs.S16Ins
