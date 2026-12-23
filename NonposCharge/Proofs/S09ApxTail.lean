import NonposCharge.Proofs.S05MtaTO
import NonposCharge.Proofs.S06MomDet
import NonposCharge.Proofs.S06InsLevel

/-!
# Proposition 9.9 (`prop:certapprox`), part 5: tails of the fields `H_ℓ` for all `ℓ ≥ J`

`sup_tail`: `|H_i| ≤ C √K' i` on `C_18` for all `i ≥ m`. `reg_tail`: oscillation at distance `2^{-ℓ}` and increments `H_{ℓ+1} - H_ℓ` on `C_17`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open NonposCharge.Proofs.S05Mta
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Apx

variable {d : ℕ}

theorem not_forall_ge {Ω : Type*} (A : ℕ → Ω → Prop) (J : ℕ) : {ω | ¬ ∀ l : ℕ, J ≤ l → A l ω} = ⋃ i : ℕ, {ω | ¬ A (J + i) ω} := by
  ext ω
  simp only [mem_ofPred_eq, mem_iUnion]
  push Not
  exact ⟨fun ⟨l, hl, h⟩ => ⟨l - J, by rwa [Nat.add_sub_cancel' hl]⟩, fun ⟨i, h⟩ => ⟨J + i, Nat.le_add_right _ _, h⟩⟩

theorem union_tail {c : ℝ} (hc : 0 < c) {C : ℝ} (hC : 0 < C) : ∃ C' : ℝ, 0 < C' ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (A : ℕ → Ω → Prop) (J : ℕ),
    (∀ l, J ≤ l → P {ω | ¬ A l ω} ≤ ENNReal.ofReal (C * tl c l)) → P {ω | ¬ ∀ l : ℕ, J ≤ l → A l ω} ≤ ENNReal.ofReal (C' * tl (c / 2) J) := by
  obtain ⟨C', hC', h⟩ := sum_tail hc
  refine ⟨C * C', by positivity, fun {Ω _ P} A J hA => ?_⟩
  rw [not_forall_ge]
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun i => hA (J + i) (Nat.le_add_right _ _)).trans ?_)
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  have h0 : ∀ k : ℕ, 0 ≤ tl c k := fun k => (Real.exp_pos _).le
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hC.le (h0 _), ← Finset.mul_sum, mul_assoc]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_trans ?_ (h J (J + n))) hC.le)
  have e : ∑ i ∈ Finset.range n, tl c (J + i) = ∑ k ∈ Finset.Ico J (J + n), tl c k := by
    rw [Finset.sum_Ico_eq_sum_range]; simp
  rw [e]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self fun k _ _ => h0 k

theorem tl_le_pow {c : ℝ} (hc : 0 < c) {q : ℝ} (hq : 0 ≤ q) : ∃ C : ℝ, 0 < C ∧ ∀ J : ℕ, tl c J ≤ C * (2 : ℝ) ^ (-(q * J)) := by
  obtain ⟨C, hC, h⟩ := absorb hc (C := 1) (q := q * Real.log 2) zero_le_one (mul_nonneg hq (Real.log_pos one_lt_two).le)
  refine ⟨C, hC, fun J => ?_⟩
  have h1 := h J
  have h2 : Real.exp (-(c / 2) * (J : ℝ) ^ 2 / Real.log ((J : ℝ) + 2)) ≤ 1 := by
    refine Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg ?_ (by linarith [log_pos' J]))
    nlinarith [mul_nonneg hc.le (sq_nonneg (J : ℝ))]
  have e : (2 : ℝ) ^ (-(q * J)) = Real.exp (-(q * Real.log 2 * J)) := by
    rw [Real.rpow_def_of_pos two_pos]; congr 1; ring
  have h3 : Real.exp (q * Real.log 2 * J) * tl c J ≤ C := by
    rw [one_mul] at h1
    exact h1.trans (mul_le_of_le_one_right hC.le h2)
  rw [e, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h3

variable [NeZero d]

theorem sup_tail (K : NoiseKernel d) : ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ K' : ℝ, 1 ≤ K' → ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (m : ℕ), 1 ≤ m →
    P {ω | ¬ ∀ i : ℕ, m ≤ i → ∀ x ∈ cbox (0 : Space d) 18, |S.H 0 i x ω| ≤ C₂ * √K' * i} ≤ ENNReal.ofReal (4 * (2 : ℝ) ^ (-(K' * m))) := by
  obtain ⟨C, hC, h⟩ := exists_sup_cbox_gaussian_tail (d := d) K.2 (show (0 : ℝ) ≤ 18 by norm_num)
  refine ⟨√(2 * d) + 2 * C + 2, by positivity, fun K' hK' {Ω _ P} S m hm => ?_⟩
  have hl := Real.log_pos one_lt_two
  have hl1 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (two_pos (α := ℝ)); linarith
  have hs1 : 1 ≤ √K' := Real.one_le_sqrt.2 hK'
  have hs2 : √K' * √K' = K' := Real.mul_self_sqrt (by linarith)
  have key : ∀ i : ℕ, m ≤ i → P {ω | ¬ ∀ x ∈ cbox (0 : Space d) 18, |S.H 0 i x ω| ≤ (√(2 * d) + 2 * C + 2) * √K' * i} ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ (-(K' * i))) := fun i hi => by
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hm.trans hi
    have hb := S.band_le (s := 0) (t := i) i.cast_nonneg
    have e0 : (2 : ℝ) ^ (-(0 : ℝ)) = 1 := by rw [neg_zero, Real.rpow_zero]
    have h1 := h S.whiteNoise (scale_pos _) (scale_le i.cast_nonneg) hb 0 (u := 2 * √K' * i) (by positivity)
    have hlog : Real.log ((2 : ℝ) ^ (-(0 : ℝ)) / (2 : ℝ) ^ (-(i : ℝ))) = i * Real.log 2 := by
      rw [← Real.rpow_sub two_pos, Real.log_rpow two_pos]; ring
    rw [hlog, e0, mul_one] at h1
    refine (measure_mono fun ω hω => ?_).trans (h1.trans (ENNReal.ofReal_le_ofReal ?_))
    · rw [mem_ofPred_eq] at hω
      push Not at hω
      obtain ⟨x, hx, hlt⟩ := hω
      refine ⟨x, hx, lt_of_le_of_lt ?_ hlt⟩
      have a1 : (i : ℝ) * Real.log 2 ≤ i := mul_le_of_le_one_right (by linarith) hl1
      have a2 : √((i : ℝ) * Real.log 2) ≤ i := (Real.sqrt_le_sqrt a1).trans (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩)
      have a3 : (i : ℝ) ≤ √K' * i := le_mul_of_one_le_left (by linarith) hs1
      have a4 := mul_le_mul_of_nonneg_left (a1.trans a3) (Real.sqrt_nonneg (2 * (d : ℝ)))
      have a5 := mul_le_mul_of_nonneg_left (a2.trans a3) hC
      have a6 := mul_le_mul_of_nonneg_left (hi1.trans a3) hC
      linarith
    · refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      rw [Real.rpow_def_of_pos two_pos]
      refine Real.exp_le_exp.2 ?_
      have e : -(2 * √K' * i) ^ 2 / (2 * ((i : ℝ) * Real.log 2)) = -(2 * K' * i / Real.log 2) := by
        rw [mul_pow, mul_pow, sq (√K'), hs2]; field_simp
      rw [e, mul_neg, neg_le_neg_iff, le_div_iff₀ hl]
      have : 0 ≤ K' * i := by positivity
      nlinarith [mul_nonneg this (sub_nonneg.2 (show Real.log 2 * Real.log 2 ≤ 1 by nlinarith))]
  rw [not_forall_ge]
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun i => (key (m + i) (Nat.le_add_right _ _)).trans (ENNReal.ofReal_le_ofReal
    (show _ ≤ 2 * (2 : ℝ) ^ (-(K' * m)) * (1 / 2 : ℝ) ^ i from ?_))).trans ?_)
  · have e : (1 / 2 : ℝ) ^ i = (2 : ℝ) ^ (-(i : ℝ)) := by rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, one_div, inv_pow]
    rw [e, mul_assoc, ← Real.rpow_add two_pos]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) zero_le_two
    push_cast
    nlinarith [i.cast_nonneg (α := ℝ)]
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) (summable_geometric_two.mul_left _), tsum_mul_left, tsum_geometric_two]
    exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)

/-- Oscillation and increments of the fields `H_ℓ` on `C_17`. -/
def Reg (f : ℕ → Space d → ℝ) (δ : ℝ) (l : ℕ) : Prop :=
  (∀ x ∈ cbox (0 : Space d) 17, ∀ y ∈ cbox (0 : Space d) 17, y ∈ cbox x ((2 : ℝ) ^ (-(l : ℝ))) → |f l x - f l y| ≤ δ * l) ∧
  ∀ x ∈ cbox (0 : Space d) 17, |f (l + 1) x - f l x| ≤ δ * l

theorem reg_tail (hd : 3 ≤ d) (K : NoiseKernel d) {δ : ℝ} (hδ : 0 < δ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (J : ℕ), P {ω | ¬ ∀ l : ℕ, J ≤ l → Reg (S.levels ω) δ l} ≤ ENNReal.ofReal (C * tl c J) := by
  set G := S06Mom.geo d 17 (by norm_num) with hG
  have hsub : ∀ x ∈ cbox (0 : Space d) 17, x ∈ G.domPlus := fun x hx => ⟨x, G.core_subset hx, fun i => by simp⟩
  obtain ⟨c₁, C₁, hc₁, hC₁, h₁⟩ := osc_tail K hδ G (Polynomial.C 1)
  obtain ⟨c₂, C₂, hc₂, hC₂, h₂⟩ := band_tail K hδ G
  have hc : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  obtain ⟨C', hC', hu⟩ := union_tail hc (add_pos hC₁ hC₂)
  refine ⟨min c₁ c₂ / 2, C', by positivity, hC', fun {Ω _ P} S J => hu _ J fun l _ => ?_⟩
  have hsplit := ae_band_split hd S ((l + 1 : ℕ) : ℝ≥0)
  refine tl_add hC₁ hC₂ l ?_ (h₁ S l) (h₂ S ((l + 1 : ℕ) : ℝ≥0) l (by push_cast; linarith) (by push_cast; linarith))
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [hsplit] with ω hω h
  by_contra hcon
  rw [mem_union, not_or] at hcon
  obtain ⟨h3, h4⟩ := hcon
  rw [notMem_ofPred_iff, not_not] at h3 h4
  refine h ⟨fun x hx y hy hxy => h3 x (hsub x hx) y (hsub y hy) fun i => ?_, fun x hx => ?_⟩
  · rw [abs_sub_comm, Polynomial.eval_C]
    exact (hxy i).trans (by linarith [scale_pos (-(l : ℝ))])
  · have h5 := hω l (by exact_mod_cast Nat.le_succ l) x
    rw [NNReal.coe_natCast] at h5
    have h6 := h4 x (hsub x hx)
    rw [NNReal.coe_natCast] at h6
    simp only [Setup.levels]
    rw [h5, add_sub_cancel_left]; exact h6

end NonposCharge.Proofs.Apx
