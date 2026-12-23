import NonposCharge.Proofs.S06InsLevel
import NonposCharge.Proofs.S02BandCov
import PositiveQMetric.S05.CenterBarrier

/-!
# Proposition 6.3 (`prop:tame`): the walk `H_j(z)`, `j ≥ m`

With probability at least `1 - C e^{-cm}`: `H_m(z) ≤ b' m` and `H_{m+i}(z) - H_m(z) ≤ a i + b m` for all integers `i ≥ 0`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S06Tam

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The Gaussian tail of `H_{s,t}(z)`, a centered variable with variance `(t-s) log 2`. -/
theorem band_upper_tail (S : Setup K P) {s t : ℝ} (hst : s < t) (z : Space d) {u : ℝ} (hu : 0 ≤ u) :
    P {ω | u ≤ S.H s t z ω} ≤ ENNReal.ofReal (Real.exp (-u ^ 2 / (2 * ((t - s) * Real.log 2)))) := by
  have := S.isProbabilityMeasure
  have hv : 0 < (t - s) * Real.log 2 := mul_pos (sub_pos.2 hst) (Real.log_pos one_lt_two)
  have hlaw := (S.band_le hst.le).hasLaw S.whiteNoise z
  have h1 : ‖HigherDimLFPP.bandVec K.1 ((2 : ℝ) ^ (-t)) ((2 : ℝ) ^ (-s)) z‖ ^ 2 = (t - s) * Real.log 2 := by
    rw [← real_inner_self_eq_norm_sq, ← bandCov_self S hst.le z]
    exact (S.bandCov_eq_inner hst.le z z).symm
  rw [h1] at hlaw
  have h2 : (((t - s) * Real.log 2).toNNReal : ℝ) = (t - s) * Real.log 2 := Real.coe_toNNReal _ hv.le
  have h := gaussian_upper_tail hlaw (by rw [h2]; exact hv) hu
  rw [h2] at h
  rw [← ENNReal.ofReal_toReal (measure_ne_top P {ω | u ≤ S.H s t z ω})]
  exact ENNReal.ofReal_le_ofReal h

theorem walk_tail (hd : 3 ≤ d) (K : NoiseKernel d) {a b b' : ℝ} (ha : 0 < a) (hb : 0 < b) (hb' : 0 < b') :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (z : Space d) (m : ℕ), 1 ≤ m →
      P {ω | ¬ (S.H 0 m z ω ≤ b' * m ∧ ∀ i : ℕ, S.H 0 ((m + i : ℕ) : ℝ) z ω - S.H 0 m z ω ≤ a * i + b * m)} ≤
        ENNReal.ofReal (C * Real.exp (-c * m)) := by
  set v := Real.log 2 with hvd
  have hv : 0 < v := Real.log_pos one_lt_two
  set r := Real.exp (-(a ^ 2 / (2 * v))) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity))
  have hc1 : 0 < b' ^ 2 / (2 * v) := by positivity
  have hc2 : 0 < a * b / v := by positivity
  refine ⟨min (b' ^ 2 / (2 * v)) (a * b / v), 1 + (1 - r)⁻¹, lt_min hc1 hc2, by have := inv_pos.2 (sub_pos.2 hr1); positivity,
    fun {Ω _ P} S z m hm => ?_⟩
  set c := min (b' ^ 2 / (2 * v)) (a * b / v) with hc
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hsplit : ∀ᵐ ω ∂P, ∀ i : ℕ, S.H 0 ((m + i : ℕ) : ℝ) z ω = S.H 0 m z ω + S.H m ((m + i : ℕ) : ℝ) z ω := by
    refine ae_all_iff.2 fun i => ?_
    filter_upwards [ae_band_split hd S ((m + i : ℕ) : ℝ≥0)] with ω hω
    have h := hω m (by exact_mod_cast Nat.le_add_right m i) z
    simpa only [NNReal.coe_natCast] using h
  have h1 : P {ω | b' * m ≤ S.H 0 m z ω} ≤ ENNReal.ofReal (Real.exp (-c * m)) := by
    refine (band_upper_tail S hm0 z (by positivity)).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    have e : -(b' * m) ^ 2 / (2 * (((m : ℝ) - 0) * v)) = -(b' ^ 2 / (2 * v)) * m := by rw [sub_zero]; field_simp
    rw [e]
    have := min_le_left (b' ^ 2 / (2 * v)) (a * b / v)
    nlinarith
  have h2 : ∀ i : ℕ, P {ω | a * ((i + 1 : ℕ) : ℝ) + b * m ≤ S.H m ((m + (i + 1) : ℕ) : ℝ) z ω} ≤ ENNReal.ofReal (Real.exp (-c * m) * r ^ i) := fun i => by
    have hi : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
    refine (band_upper_tail S (by push_cast; linarith [i.cast_nonneg (α := ℝ)]) z (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hr, ← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have e : ((m + (i + 1) : ℕ) : ℝ) - m = ((i + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [e]
    set n : ℝ := ((i + 1 : ℕ) : ℝ) with hn
    have hin : (i : ℝ) ≤ n := by rw [hn]; push_cast; linarith
    have e2 : -(a * n + b * m) ^ 2 / (2 * (n * v)) = -(a ^ 2 / (2 * v)) * n - a * b / v * m - (b * m) ^ 2 / (2 * (n * v)) := by
      field_simp; ring
    rw [e2]
    have h3 : 0 ≤ (b * m) ^ 2 / (2 * (n * v)) := by positivity
    have h4 := min_le_right (b' ^ 2 / (2 * v)) (a * b / v)
    have h5 : 0 < a ^ 2 / (2 * v) := by positivity
    nlinarith
  have hsub : {ω | ¬ (S.H 0 m z ω ≤ b' * m ∧ ∀ i : ℕ, S.H 0 ((m + i : ℕ) : ℝ) z ω - S.H 0 m z ω ≤ a * i + b * m)} ≤ᵐ[P]
      ({ω | b' * m ≤ S.H 0 m z ω} ∪ ⋃ i : ℕ, {ω | a * ((i + 1 : ℕ) : ℝ) + b * m ≤ S.H m ((m + (i + 1) : ℕ) : ℝ) z ω} : Set Ω) := by
    filter_upwards [hsplit] with ω hω h
    rcases not_and_or.1 (show ¬ (_ ∧ _) from h) with h | h
    · exact Or.inl (not_le.1 h).le
    · push Not at h
      obtain ⟨i, hi⟩ := h
      rcases i with _ | i
      · simp only [Nat.add_zero, sub_self, Nat.cast_zero, mul_zero, zero_add] at hi
        exact absurd hi (not_lt.2 (by positivity))
      · refine Or.inr (mem_iUnion.2 ⟨i, ?_⟩)
        rw [hω, add_sub_cancel_left] at hi
        exact hi.le
  refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ((add_le_add h1 ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum h2))).trans ?_))
  have hs := (summable_geometric_of_lt_one hr0.le hr1).mul_left (Real.exp (-c * m))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hs, tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1,
    ← ENNReal.ofReal_add (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (inv_nonneg.2 (sub_nonneg.2 hr1.le)))]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end NonposCharge.Proofs.S06Tam
