import ChargeContinuity.SepPinCov
import ChargeContinuity.SepTail

/-!
# Differences of pins along the scales (paper, (4.6))

The pin of the field `h` at the center `z` and scale `r` is `affineComp r z h η = (h, r^{-d} η ((· - z)/r))` for a test function `η`. The differences are defined for the field modulo constants.

* `pin_sum_tail`: one sequence of centers `z j` with `|z j - x| ≤ c A^{-j}`: for every rate `C₁` there is `C₆` with `P (∑ |m_j - m_{j-1}| ≥ C₆ N) ≤ exp (-C₁ N)`, `N` the number of scales.
* `pin_sum_all_points`: the same for the sites of all points of a ball at once.
* `pin_change_tail`: one difference of pins with radii and centers in a bounded range (the coarsest pin).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open HigherDimLFPP (Rd)
open HigherDimLQGMetric

namespace ChargeContinuity.Sep

variable {d : ℕ}

theorem row_sum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (s : Finset ℤ) (i : ℤ) : ∑ j ∈ s, q ^ (j - i).natAbs ≤ 1 + 2 * (q / (1 - q)) := by
  classical
  have h1 := sum_geom_le hq0 hq1 (s.filter fun j => i < j) (fun j => (j - i).natAbs) (fun a ha b hb hab => by
    have h1 := (Finset.mem_filter.1 ha).2; have h2 := (Finset.mem_filter.1 hb).2; simp only at hab; omega) (fun a ha => by have := (Finset.mem_filter.1 ha).2; omega)
  have h2 := sum_geom_le hq0 hq1 (s.filter fun j => j < i) (fun j => (j - i).natAbs) (fun a ha b hb hab => by
    have h1 := (Finset.mem_filter.1 ha).2; have h2 := (Finset.mem_filter.1 hb).2; simp only at hab; omega) (fun a ha => by have := (Finset.mem_filter.1 ha).2; omega)
  have h3 : ∑ j ∈ s, q ^ (j - i).natAbs ≤ ∑ j ∈ s, ((if i < j then q ^ (j - i).natAbs else 0) + (if j < i then q ^ (j - i).natAbs else 0) + if j = i then 1 else 0) := by
    refine Finset.sum_le_sum fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.not_gt, h.ne']
    · simp [h]
    · simp [h, h.not_gt, h.ne]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter] at h3
  have h4 : ∑ j ∈ s, (if j = i then (1 : ℝ) else 0) ≤ 1 := by rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
  linarith

/-- the difference of the pins of the scales `A^{-j}` and `A^{-(j-1)}`, for the centers `z` -/
def pinStep (η : TestRd d) (A : ℝ) (z : ℤ → Rd d) (h : DistRd d) (j : ℤ) : ℝ := affineComp (A ^ (-j)) (z j) h η - affineComp (A ^ (-(j - 1))) (z (j - 1)) h η

/-- **(4.6) for one sequence of centers.** -/
theorem pin_sum_tail (hd : 1 ≤ d) (η : TestRd d) {A c : ℝ} (hA : 1 < A) (hc : 0 ≤ c) (C₁ : ℝ) : ∃ C₆ : ℝ, 0 < C₆ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}, IsWholeSpaceLGF h P →
    ∀ (n₁ n₂ : ℤ) (x : Rd d) (z : ℤ → Rd d), (∀ j ∈ Finset.Icc (n₁ - 1) n₂, ‖z j - x‖ ≤ c * A ^ (-j)) →
      P.real {ω | C₆ * (Finset.Icc n₁ n₂).card ≤ ∑ j ∈ Finset.Icc n₁ n₂, |pinStep η A z (h ω) j|} ≤ Real.exp (-(C₁ * (Finset.Icc n₁ n₂).card)) := by
  have hA0 : 0 < A := by linarith
  have hr : ∀ j : ℤ, 0 < A ^ (-j) := fun j => by positivity
  obtain ⟨C, hC, hcov⟩ := cov_pinDiff hd η hA hc
  have hq0 : 0 ≤ A⁻¹ := by positivity
  have hq1 : A⁻¹ < 1 := inv_lt_one_of_one_lt₀ hA
  set G := 1 + 2 * (A⁻¹ / (1 - A⁻¹)) with hG
  have hG0 : 0 < G := by have := div_nonneg hq0 (sub_nonneg.2 hq1.le); linarith
  refine ⟨C * G / 2 + 1 + |C₁|, by positivity, fun {Ω _ P _ h} hh n₁ n₂ x z hz => ?_⟩
  set N := (Finset.Icc n₁ n₂).card with hN
  let D : Finset.Icc n₁ n₂ → TestRd0 d := fun j => pinDiff η (z j) (A ^ (-(j : ℤ))) (z (j - 1)) (A ^ (-((j : ℤ) - 1))) (hr _) (hr _)
  have hz1 : ∀ j ∈ Finset.Icc n₁ n₂, ‖z j - x‖ ≤ c * A ^ (-j) ∧ ‖z (j - 1) - x‖ ≤ c * A ^ (-(j - 1)) := by
    intro j hj
    have hj' := Finset.mem_Icc.1 hj
    exact ⟨hz j (Finset.mem_Icc.2 (by omega)), hz (j - 1) (Finset.mem_Icc.2 (by omega))⟩
  have hD : ∀ i j, |logCovRd (D i).1 (D j).1| ≤ C * A⁻¹ ^ ((j : ℤ) - i).natAbs := by
    intro i j
    rcases le_total (i : ℤ) j with hij | hij
    · rw [markov_logCovRd_comm hd]
      refine (hcov x z hr i j hij (hz1 i i.2).1 (hz1 i i.2).2 (hz1 j j.2).1 (hz1 j j.2).2).trans_eq ?_
      congr 2; omega
    · refine (hcov x z hr j i hij (hz1 j j.2).1 (hz1 j j.2).2 (hz1 i i.2).1 (hz1 i i.2).2).trans_eq ?_
      congr 2; omega
  have hW : ∑ i, ∑ j, |logCovRd (D i).1 (D j).1| ≤ C * G * N := by
    calc _ ≤ ∑ _i : Finset.Icc n₁ n₂, C * G := Finset.sum_le_sum fun i _ => by
          refine (Finset.sum_le_sum fun j _ => hD i j).trans ?_
          rw [← Finset.mul_sum, Finset.sum_coe_sort (Finset.Icc n₁ n₂) fun j => A⁻¹ ^ (j - (i : ℤ)).natAbs]
          exact mul_le_mul_of_nonneg_left (row_sum hq0 hq1 _ _) hC.le
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm]
  have h1 := lgf_abs_sum_tail hh D hW ((C * G / 2 + 1 + |C₁|) * N)
  have e : ∀ ω, ∑ i, |h ω (D i).1| = ∑ j ∈ Finset.Icc n₁ n₂, |pinStep η A z (h ω) j| := by
    intro ω
    rw [← Finset.sum_coe_sort (Finset.Icc n₁ n₂) fun j => |pinStep η A z (h ω) j|]
    exact Finset.sum_congr rfl fun i _ => by rw [apply_pinDiff]; rfl
  simp only [e, Fintype.card_coe] at h1
  refine h1.trans ?_
  have h2 : (2 : ℝ) ^ N ≤ Real.exp N := by
    rw [← mul_one (N : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
  refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h3 : C₁ * N ≤ |C₁| * N := mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)
  linarith

/-- **(4.6) for all points of a ball at once**, with the sites of `SepPoints` as centers (any mesh `s`). -/
theorem pin_sum_all_points (hd : 1 ≤ d) (η : TestRd d) {A s : ℝ} (hA : 1 < A) (hs : 0 < s) (C₁ : ℝ) : ∃ C₆ : ℝ, 0 < C₆ ∧ ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}, IsWholeSpaceLGF h P →
    ∀ n₁ n₂ : ℤ, P {ω | ∃ x : Rd d, ‖x‖ ≤ R ∧ C₆ * (Finset.Icc n₁ n₂).card ≤ ∑ j ∈ Finset.Icc n₁ n₂, |pinStep η A (fun j => site s A n₂ j x) (h ω) j|} ≤
      ENNReal.ofReal (C * (1 + A ^ n₂) ^ d * Real.exp (-(C₁ * (Finset.Icc n₁ n₂).card))) := by
  have hA0 : 0 < A := by linarith
  obtain ⟨C₆, hC₆, ht⟩ := pin_sum_tail hd η hA (c := d * s) (by positivity) C₁
  refine ⟨C₆, hC₆, fun R hR => ⟨(2 * (R / s) + 5) ^ d, by positivity, fun {Ω _ P _ h} hh n₁ n₂ => ?_⟩⟩
  have h1 := all_points (d := d) hs hA.le hR P n₂ (fun z => {ω | C₆ * (Finset.Icc n₁ n₂).card ≤ ∑ j ∈ Finset.Icc n₁ n₂, |pinStep η A z (h ω) j|})
    (δ := ENNReal.ofReal (Real.exp (-(C₁ * (Finset.Icc n₁ n₂).card)))) fun x _ => by
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (ht hh n₁ n₂ x _ fun j hj => norm_site_sub_le hs hA.le (Finset.mem_Icc.1 hj).2 x)
  rwa [← ENNReal.ofReal_mul (by positivity)] at h1

/-- **One change of pin**, radii in `[r₀, R]` and centers in `B(0,R)`. -/
theorem pin_change_tail (hd : 1 ≤ d) (η : TestRd d) {r₀ R : ℝ} (h0 : 0 < r₀) : ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}, IsWholeSpaceLGF h P →
    ∀ (z z' : Rd d) (r r' : ℝ), ‖z‖ ≤ R → ‖z'‖ ≤ R → r₀ ≤ r → r ≤ R → r₀ ≤ r' → r' ≤ R → ∀ t : ℝ, P.real {ω | t ≤ |affineComp r z (h ω) η - affineComp r' z' (h ω) η|} ≤ C * Real.exp (-t) := by
  obtain ⟨L, hL, hlip⟩ := exists_lip η
  obtain ⟨b, hb0, hb⟩ : ∃ b : ℝ, 0 ≤ b ∧ tsupport η ⊆ Metric.closedBall 0 b := by
    obtain ⟨b, hb⟩ := η.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
    exact ⟨max b 0, le_max_right _ _, hb.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩
  obtain ⟨I, hI, h⟩ := cov_lip hd (R + b * R)
  set W := I * (2 * L * (r₀ ^ (d + 1))⁻¹) * (R + b * R) * 1 ^ d * (2 * ∫ u, |η u|) with hW
  refine ⟨2 * Real.exp (W / 2), by positivity, fun {Ω _ P _ f} hf z z' r r' hz hz' h1 h2 h1' h2' t => ?_⟩
  have hr : 0 < r := h0.trans_le h1
  have hr' : 0 < r' := h0.trans_le h1'
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  obtain ⟨p1, p2, p3⟩ := pinDiff_facts (x := 0) (ρ := R + b * R) hb hL hlip (z := z) (z' := z') hr hr' h0 h1 h1' (by rw [sub_zero]; gcongr) (by rw [sub_zero]; gcongr)
  have h3 := h 0 1 (R + b * R) _ one_pos (by positivity) (mul_one _).ge _ _ p1 (by rwa [mul_one]) p2
  have h4 := lgf_abs_sum_tail hf (fun _ : Unit => pinDiff η z r z' r' hr hr') (W := W) (by
    simp only [Finset.univ_unique, Finset.sum_singleton]
    exact h3.trans (mul_le_mul_of_nonneg_left p3 (by positivity))) t
  simp only [Finset.univ_unique, Finset.sum_singleton, apply_pinDiff, Fintype.card_unit, pow_one] at h4
  refine h4.trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]; rfl

end ChargeContinuity.Sep
