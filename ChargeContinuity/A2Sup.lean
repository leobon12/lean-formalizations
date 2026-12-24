import ChargeContinuity.A2Defs

/-!
# `StA2`, (c) first half and (d): the maximum of `|H_k|`

* `H_sup_tail`: `P{sup_F |H_k| > C(k+1) + u} ≤ C e^{-cu²/(k+1)}`
* `H_slope_tail`: `P{sup_F |H_k| > (√(2d) + ε) k log 2} ≤ C e^{-ck}`
* `measurableSet_exists_lt`: events `{∃ x ∈ A, a < f ω x}` are measurable for every set `A`, if `f` is continuous in `x`; `measurableSet_H`: the events above

The constants depend on `K, F, ε` only. Both follow from `HigherDimLQGMetric.DGZ.exists_sup_cbox_gaussian_tail`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric NonposCharge.Proofs
open NonposCharge (Setup)
open HigherDimLFPP.DGZ (cbox)
open scoped ENNReal NNReal

namespace ChargeContinuity.A2

variable {d : ℕ}

theorem measurableSet_exists_lt {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E] [SecondCountableTopology E] (A : Set E) {f : Ω → E → ℝ} (hf : ∀ ω, Continuous (f ω))
    (hm : ∀ x, Measurable fun ω => f ω x) (a : ℝ) : MeasurableSet {ω | ∃ x ∈ A, a < f ω x} := by
  have h := (S05Mta.measurableSet_forall_le _ A a hf fun x _ => hm x).compl
  convert h using 1
  ext ω; simp

variable [NeZero d]

theorem measurableSet_H {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ) (F : Set (Space d)) (a : ℝ) : MeasurableSet {ω | ∃ x ∈ F, a < |S.H 0 k x ω|} :=
  measurableSet_exists_lt F (f := fun ω x => |S.H 0 k x ω|) (fun ω => (S.continuous_H k.cast_nonneg ω).abs) (fun x => (S.measurable_H k.cast_nonneg x).abs) a

variable (K : NoiseKernel d)

theorem exists_band_tail (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ) (u : ℝ), 0 ≤ u →
    P {ω | ∃ x ∈ cbox (0 : Space d) N, √(2 * d) * (k * Real.log 2) + C * √(k * Real.log 2) + C + u < |S.H 0 k x ω|} ≤ ENNReal.ofReal (2 * Real.exp (-u ^ 2 / (2 * (k * Real.log 2)))) := by
  obtain ⟨C, hC, h⟩ := HigherDimLQGMetric.DGZ.exists_sup_cbox_gaussian_tail (d := d) K.2 (Nat.cast_nonneg (α := ℝ) N)
  refine ⟨C, hC, fun {Ω _ P} S k u hu => ?_⟩
  have hb := S.band_le (s := 0) (t := k) k.cast_nonneg
  rw [neg_zero, Real.rpow_zero] at hb
  have hlog : Real.log ((1 : ℝ) / (2 : ℝ) ^ (-(k : ℝ))) = k * Real.log 2 := by
    rw [Real.rpow_neg two_pos.le, one_div, inv_inv, Real.log_rpow two_pos]
  have h1 := h S.whiteNoise (scale_pos _) (by simpa using scale_le (s := 0) (t := (k : ℝ)) k.cast_nonneg) hb (0 : Space d) hu
  rwa [hlog, mul_one] at h1

/-- **(c), first half.** -/
theorem H_sup_tail {F : Set (Space d)} (hF : Bornology.IsBounded F) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ) (u : ℝ), 0 ≤ u →
      P {ω | ∃ x ∈ F, C * (k + 1) + u < |S.H 0 k x ω|} ≤ ENNReal.ofReal (C * Real.exp (-c * u ^ 2 / (k + 1))) := by
  obtain ⟨N, hN, -⟩ := StrongConfluence.Gbd.exists_cbox_of_isBounded hF
  obtain ⟨C₁, hC₁, h⟩ := exists_band_tail K N
  set C : ℝ := √(2 * d) + 2 * C₁ + 2 with hC
  have hs : 0 ≤ √(2 * (d : ℝ)) := Real.sqrt_nonneg _
  refine ⟨1 / 2, C, by norm_num, by positivity, fun {Ω _ P} S k u hu => ?_⟩
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : {ω | ∃ x ∈ F, C * ((0 : ℕ) + 1) + u < |S.H 0 (0 : ℕ) x ω|} = ∅ := eq_empty_of_forall_notMem fun ω ⟨x, _, hx⟩ => by
      rw [Nat.cast_zero, S.band_self, abs_zero] at hx
      have : 0 ≤ C * (0 + 1) + u := by positivity
      exact hx.not_ge this
    rw [this, measure_empty]; exact zero_le
  have hl := Real.log_pos one_lt_two
  have hl1 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (two_pos (α := ℝ)); linarith
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  set v : ℝ := k * Real.log 2 with hv
  have hv0 : 0 < v := mul_pos hkr hl
  have hvk : v ≤ k + 1 := by nlinarith
  have hvs : √v ≤ k + 1 := by rw [Real.sqrt_le_left (by positivity)]; nlinarith
  refine (measure_mono ?_).trans ((h S k u hu).trans (ENNReal.ofReal_le_ofReal ?_))
  · rintro ω ⟨x, hx, hlt⟩
    refine ⟨x, hN hx, lt_of_le_of_lt ?_ hlt⟩
    have a1 : √(2 * d) * v ≤ √(2 * d) * (k + 1) := mul_le_mul_of_nonneg_left hvk hs
    have a2 : C₁ * √v ≤ C₁ * (k + 1) := mul_le_mul_of_nonneg_left hvs hC₁
    have a3 : C₁ ≤ C₁ * (k + 1) := le_mul_of_one_le_right hC₁ (by linarith)
    rw [hC]; linarith
  · refine mul_le_mul (by rw [hC]; linarith) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
    have a2 : u ^ 2 / (2 * (k + 1)) ≤ u ^ 2 / (2 * v) := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have a3 : -(1 / 2) * u ^ 2 / (k + 1) = -(u ^ 2 / (2 * (k + 1))) := by field_simp
    rw [a3, neg_div]; linarith

/-- **(d).** -/
theorem H_slope_tail {F : Set (Space d)} (hF : Bornology.IsBounded F) {ε : ℝ} (hε : 0 < ε) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ),
      P {ω | ∃ x ∈ F, (√(2 * d) + ε) * (k * Real.log 2) < |S.H 0 k x ω|} ≤ ENNReal.ofReal (C * Real.exp (-c * k)) := by
  obtain ⟨N, hN, -⟩ := StrongConfluence.Gbd.exists_cbox_of_isBounded hF
  obtain ⟨C₁, hC₁, h⟩ := exists_band_tail K N
  have hl := Real.log_pos one_lt_two
  set B : ℝ := C₁ ^ 2 / ε + C₁ with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨ε ^ 2 * Real.log 2 / 8, 2 * Real.exp (ε * B / 2), by positivity, by positivity, fun {Ω _ P} S k => ?_⟩
  have := S.isProbabilityMeasure
  set v : ℝ := k * Real.log 2 with hv
  have hv0 : 0 ≤ v := by positivity
  have e : -(ε ^ 2 * Real.log 2 / 8) * k = -(ε ^ 2 * v / 8) := by rw [hv]; ring
  have hE : 1 ≤ Real.exp (ε * B / 2) := Real.one_le_exp (by positivity)
  rw [e]
  rcases le_or_gt B (ε / 4 * v) with hle | hgt
  · refine (measure_mono ?_).trans ((h S k (ε / 2 * v) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_))
    · rintro ω ⟨x, hx, hlt⟩
      refine ⟨x, hN hx, lt_of_le_of_lt ?_ hlt⟩
      have a1 : C₁ * √v ≤ ε / 4 * v + C₁ ^ 2 / ε := by
        have q := sq_nonneg (ε / 2 * √v - C₁)
        have q2 := Real.sq_sqrt hv0
        have q3 : ε * (ε / 4 * v + C₁ ^ 2 / ε - C₁ * √v) = (ε / 2 * √v - C₁) ^ 2 := by
          rw [sub_sq, mul_pow, q2]; field_simp; ring
        have q4 : 0 ≤ ε / 4 * v + C₁ ^ 2 / ε - C₁ * √v := by
          by_contra hn
          have := mul_neg_of_pos_of_neg hε (not_le.1 hn)
          linarith
        linarith
      rw [hB] at hle
      rw [← hv]; linarith
    · refine mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
      rw [← hv]
      rcases hv0.eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · refine le_of_eq ?_; field_simp; ring
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc, ← Real.exp_add]
    have : 0 ≤ ε * B / 2 + -(ε ^ 2 * v / 8) := by nlinarith
    linarith [Real.one_le_exp this]

end ChargeContinuity.A2
