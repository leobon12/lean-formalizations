import NonposCharge.Proofs.S03InvGood
import NonposCharge.Proofs.S03LowDet
import PositiveQMetric.Prelim.E21PolynomialOscillation

/-!
# The exceptional events in the proof of Lemma 3.6 (`lem:lowratio`)

For large `m`, uniformly in `s`: the components of bad vertices are small and `H_m` varies by at most `δ m` on their scale, with probability `≥ 1 - ε`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.Perc
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- A geometric factor beats a polynomial one. -/
theorem eventually_pow_mul_le (k : ℕ) (B : ℝ) {r ε : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, B * ((m : ℝ) ^ k * r ^ m) < ε := by
  have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one k (by rwa [abs_of_nonneg hr0] : |r| < 1)).const_mul B
  rw [mul_zero] at h
  exact h.eventually_lt_const hε

/-- The number of vertices of a component of diameter `≤ A m`, plus one. -/
theorem card_bound (d A : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (((2 * (A * m) + 1) ^ d : ℕ) : ℝ) + 1 ≤ 2 * (2 * (A : ℝ) + 1) ^ d * (m : ℝ) ^ d := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (2 * ((A : ℝ) * m) + 1) ^ d ≤ (2 * (A : ℝ) + 1) ^ d * (m : ℝ) ^ d := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) d
  have h2 : (1 : ℝ) ≤ (2 * ((A : ℝ) * m) + 1) ^ d := one_le_pow₀ (by nlinarith [show (0 : ℝ) ≤ A * m by positivity])
  push_cast
  linarith

/-- The cluster event: for a threshold `θ` and a factor `A`, bad components which meet the box have diameter less than `A m`, outside a small event. -/
theorem cluster_event [NeZero d] (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ (θ : ℝ) (A : ℕ), 0 < θ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (s : ℝ≥0),
        P (largeBadKComponent 3 (shellBad S ξ θ m (s + m)) (boxF 0 (3 * 2 ^ m)) ((A * m : ℕ) : ℝ)) ≤ ENNReal.ofReal ε := by
  obtain ⟨R, hR⟩ : ∃ R, IsKernelRadius K R := by
    obtain ⟨ρ, -, hρ⟩ := K.2.exists_radius
    exact ⟨max ρ 1, le_max_right _ _, fun v hv => hρ v ((le_max_left _ _).trans hv.le)⟩
  obtain ⟨p, c, C, hp, hc, hC, H⟩ := cluster_tail_of_dist_le hd (R₀ := 4 + 2 * R) (by linarith [hR.1]) (k := 3) (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set A : ℕ := ⌈((d : ℝ) * Real.log 2 + 1) / c⌉₊ + 1 with hA
  have hcA : (d : ℝ) * Real.log 2 + 1 ≤ c * A := by
    have h1 := Nat.le_ceil (((d : ℝ) * Real.log 2 + 1) / c)
    rw [div_le_iff₀ hc] at h1
    rw [hA]
    push_cast
    nlinarith
  refine ⟨p, A, hp, fun ε hε => ?_⟩
  filter_upwards [eventually_pow_mul_le 0 (C * 7 ^ d) (Real.exp_pos (-1)).le (Real.exp_lt_one_iff.2 (by norm_num)) hε, eventually_ge_atTop 1]
    with m hm hm1 Ω _ P S s
  have := S.isProbabilityMeasure
  have hmt : (m : ℝ≥0) ≤ s + m := le_add_self
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hl : (1 : ℝ) ≤ ((A * m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by omega) hm1
  have h := H P (shellBad S ξ p m (s + m)) (fun z => measurableSet_shellBad hd hξ hR S p hmt z) (finiteRange_shellBad hd hξ hR S p hmt)
    (fun z => measure_shellBad_le hd hξ S hp hmt z) (fun _ => -((3 * 2 ^ m : ℕ) : ℤ)) (fun _ => ((3 * 2 ^ m : ℕ) : ℤ))
    ((2 * (3 * 2 ^ m) + 1) ^ d) _ (by rw [← boxF_eq_Icc, card_boxF]) hl
  rw [← boxF_eq_Icc] at h
  refine h.trans (ENNReal.ofReal_le_ofReal (le_trans ?_ hm.le))
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ one_le_two
  have hN : (((2 * (3 * 2 ^ m) + 1) ^ d : ℕ) : ℝ) ≤ 7 ^ d * Real.exp ((d : ℝ) * Real.log 2 * m) := by
    have e : Real.exp ((d : ℝ) * Real.log 2 * m) = ((2 : ℝ) ^ m) ^ d := by
      rw [show (d : ℝ) * Real.log 2 * m = ((m * d : ℕ) : ℝ) * Real.log 2 by push_cast; ring, Real.exp_nat_mul,
        Real.exp_log two_pos, pow_mul]
    rw [e, ← mul_pow]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  have hexp : Real.exp ((d : ℝ) * Real.log 2 * m) * Real.exp (-c * ((A * m : ℕ) : ℝ)) ≤ Real.exp (-1) ^ m := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    push_cast
    nlinarith
  calc C * (((2 * (3 * 2 ^ m) + 1) ^ d : ℕ) : ℝ) * Real.exp (-c * ((A * m : ℕ) : ℝ))
      ≤ C * (7 ^ d * Real.exp ((d : ℝ) * Real.log 2 * m)) * Real.exp (-c * ((A * m : ℕ) : ℝ)) := by gcongr
    _ = C * 7 ^ d * (Real.exp ((d : ℝ) * Real.log 2 * m) * Real.exp (-c * ((A * m : ℕ) : ℝ))) := by ring
    _ ≤ C * 7 ^ d * Real.exp (-1) ^ m := by gcongr
    _ = _ := by rw [pow_zero, one_mul]

/-- The oscillation event: `H_m` varies by at most `δ m` over distances `B m^d 2^{-m}` in `C_2`, outside a small event. -/
theorem oscillation_event [NeZero d] (K : NoiseKernel d) {B δ ε : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P),
      P {ω | ∃ x ∈ cbox (0 : Space d) 2, ∃ y ∈ cbox (0 : Space d) 2, ‖x - y‖ ≤ B * (m : ℝ) ^ d * (2 : ℝ) ^ (-(m : ℝ)) ∧
        δ * m < |S.H 0 m x ω - S.H 0 m y ω|} ≤ ENNReal.ofReal ε := by
  obtain ⟨C, c, hC, hc, h⟩ := sharp_field_polynomial_oscillation_tail K.2 hB zero_le_two (Nat.cast_nonneg d) hδ (0 : Space d)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop 1,
    eventually_pow_mul_le 0 C (Real.exp_pos (-(c / 2))).le (Real.exp_lt_one_iff.2 (by linarith)) hε] with m hm hm1 hCm Ω _ P S
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hb := S.band_le (s := 0) (t := m) m.cast_nonneg
  rw [neg_zero, Real.rpow_zero] at hb
  refine (measure_mono ?_).trans ((hm S.whiteNoise hb).trans (ENNReal.ofReal_le_ofReal ?_))
  · rintro ω ⟨x, hx, y, -, hxy, hlt⟩
    have hρ : B * (m : ℝ) ^ d * (2 : ℝ) ^ (-(m : ℝ)) ≤ B * ((1 + (m : ℝ)) ^ (d : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) := by
      rw [Real.rpow_natCast, mul_assoc]
      gcongr
      linarith
    refine ⟨x, hx, x, fun i => ?_, y, fun i => ?_, hlt⟩
    · rw [sub_self, abs_zero]
      positivity
    · have h1 := HigherDimLFPP.DGZ.abs_apply_le_norm (x - y) i
      rw [PiLp.sub_apply, abs_sub_comm] at h1
      exact h1.trans (hxy.trans hρ)
  · refine le_trans ?_ hCm.le
    rw [pow_zero, one_mul, ← Real.exp_nat_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le
    have hl0 : 0 < Real.log ((m : ℝ) + 2) := Real.log_pos (by linarith)
    have hl1 : Real.log ((m : ℝ) + 2) ≤ 2 * m := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (m : ℝ) + 2 by positivity)
      linarith
    rw [div_le_iff₀ hl0]
    have h3 := mul_le_mul_of_nonneg_left hl1 (show 0 ≤ c / 2 * m by positivity)
    nlinarith

end NonposCharge.Proofs
