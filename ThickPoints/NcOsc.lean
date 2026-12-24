import ThickPoints.NcTools

/-!
# Step F8, part 2: one band

* `osc`: the oscillations of a band `H_{s,t}` in the cells of side `2^{-t}` of the cube `Q_{N^κ}` are `O(√N)` outside probability `e^{-LN}`;
* `sup_bound`: Lemma 2.1 (ii); `point_bound`: Lemma 2.1 (iii).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open scoped ENNReal NNReal

namespace ThickPoints.Nc
open RT1

variable {d : ℕ}

theorem log_two_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]

section Band
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {K : Space d → ℝ} {s t : ℝ} {H : Space d → Ω → ℝ}

/-- `E H_{s,t}(x)² = (t-s) log 2`. -/
theorem second_moment (hK : IsBandKernel K) (hW : IsWhiteNoise P W) (hst : s ≤ t) (hH : IsBand P W K s t H) (x : Space d) :
    ∫ ω, H x ω ^ 2 ∂P = (t - s) * Real.log 2 := by
  rw [← ST.bandCov_self hK hst x, ← ST.covariance_isBand hK hW hH x x, covariance_self (hH.measurable x).aemeasurable,
    variance_of_integral_eq_zero (hH.measurable x).aemeasurable (hH.integral_eq_zero hW x)]

theorem point_tail (hK : IsBandKernel K) (hW : IsWhiteNoise P W) (hst : s ≤ t) (hH : IsBand P W K s t H) (x : Space d) {v a : ℝ} (hv : 0 < v)
    (hvar : t - s ≤ v) (ha : 0 ≤ a) : P {ω | a < |H x ω|} ≤ ENNReal.ofReal (2 * Real.exp (-a ^ 2 / (2 * v))) := by
  have := hW.isProbabilityMeasure
  refine tail ((hH.isGaussianProcess hW).hasGaussianLaw_eval x) (hH.integral_eq_zero hW x) hv ?_ ha
  rw [second_moment hK hW hst hH x]
  have := log_two_le
  nlinarith [sub_nonneg.2 hst]

end Band

/-- Oscillations of a band in the cells of its own size. -/
theorem osc (h1 : StF1) (h7 : StF7) (K : Space d → ℝ) (hK : IsBandKernel K) (κ L : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ), IsWhiteNoise P W → ∀ N : ℕ, 1 ≤ N →
      ∀ (s t : ℝ) (H : Space d → Ω → ℝ), s ≤ t → t ≤ κ * N → IsBand P W K s t H →
        ∃ G : Finset (Space d), (G.card : ℝ) ≤ Real.exp (d * (2 * κ + 2) * N) ∧ (∀ x ∈ cube ((N : ℝ) ^ κ), ∃ z ∈ G, x ∈ cubeAt z ((2 : ℝ) ^ (-t))) ∧
          P {ω | ∃ z ∈ G, ∃ x ∈ cubeAt z ((2 : ℝ) ^ (-t)), C * √N < |H x ω - H z ω|} ≤ ENNReal.ofReal (Real.exp (-(L * N))) := by
  obtain ⟨ν, C7, hν, hν1, hC7, h7, -⟩ := h7 K hK
  obtain ⟨C1, hC1, h1⟩ := h1 d ν hν hν1
  set D : ℝ := d * (2 * κ + 2) + L with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨C1 * √C7 * (1 + √D), by positivity, ?_⟩
  intro Ω _ P W hW N hN s t H hst ht hH
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨G, hG1, hG2⟩ := exists_grid_band d κ N hN ht
  refine ⟨G, hG1, hG2, ?_⟩
  have hb : (0 : ℝ) < 2 ^ (-t) := Real.rpow_pos_of_pos two_pos _
  have hu : 1 + √(D * N) ≤ (1 + √D) * √N := by
    rw [Real.sqrt_mul hD0, add_mul, one_mul]
    gcongr
    exact Real.one_le_sqrt.2 hN'
  have key : ∀ z ∈ G, P {ω | ∃ x ∈ cubeAt z ((2 : ℝ) ^ (-t)), C1 * √C7 * (1 + √D) * √N < |H x ω - H z ω|} ≤
      ENNReal.ofReal (1 * Real.exp (-(d * (2 * κ + 2) * N + L * N))) := by
    intro z _
    have h2 := h1 P H (hH.isGaussianProcess hW) (hH.integral_eq_zero hW) hH.continuous z (2 ^ (-t)) (√C7) hb (Real.sqrt_nonneg _)
      (fun x _ y _ => by
        have h3 := (h7 P W hW s t H hst hH).1 x y
        rw [Real.sq_sqrt hC7, Real.rpow_neg two_pos.le, div_inv_eq_mul, mul_comm ‖x - y‖]
        exact h3) (√(D * N)) (Real.sqrt_nonneg _)
    refine (measure_mono ?_).trans (h2.trans (le_of_eq ?_))
    · rintro ω ⟨x, hx, h⟩
      refine ⟨x, hx, lt_of_le_of_lt ?_ h⟩
      rw [mul_assoc (C1 * √C7)]
      exact mul_le_mul_of_nonneg_left hu (by positivity)
    · rw [Real.sq_sqrt (by positivity), one_mul, hD]; congr 2; ring
  have h3 := union_exp (P := P) G _ zero_le_one hG1 key
  rw [one_mul] at h3
  refine (measure_mono ?_).trans h3
  rintro ω ⟨z, hz, h⟩
  exact mem_biUnion hz h

/-- Lemma 2.1 (ii). -/
theorem sup_bound (h1 : StF1) (h7 : StF7) (K : Space d → ℝ) (hK : IsBandKernel K) (κ L : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ), IsWhiteNoise P W → ∀ N : ℕ, 1 ≤ N →
      ∀ (s t : ℝ) (H : Space d → Ω → ℝ), s ≤ t → t ≤ κ * N → IsBand P W K s t H →
        P {ω | ∃ x ∈ cube ((N : ℝ) ^ κ), C * √(N * (1 + t - s)) < |H x ω|} ≤ ENNReal.ofReal (3 * Real.exp (-(L * N))) := by
  obtain ⟨C, hC, h⟩ := osc h1 h7 K hK κ L
  set D : ℝ := d * (2 * κ + 2) + L with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨C + √(2 * D), by positivity, ?_⟩
  intro Ω _ P W hW N hN s t H hst ht hH
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨G, hG1, hG2, hG3⟩ := h P W hW N hN s t H hst ht hH
  have hv : 0 < 1 + t - s := by linarith
  have key : ∀ z ∈ G, P {ω | √(2 * D) * √(N * (1 + t - s)) < |H z ω|} ≤ ENNReal.ofReal (2 * Real.exp (-(d * (2 * κ + 2) * N + L * N))) := by
    intro z _
    refine (point_tail hK hW hst hH z hv (by linarith) (by positivity)).trans (le_of_eq ?_)
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    congr 3
    field_simp
    rw [hD]; ring
  have h3 := union_exp (P := P) G _ zero_le_two hG1 key
  have h4 : ENNReal.ofReal (3 * Real.exp (-(L * N))) = ENNReal.ofReal (Real.exp (-(L * N))) + ENNReal.ofReal (2 * Real.exp (-(L * N))) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  rw [h4]
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add hG3 h3))
  rintro ω ⟨x, hx, hxω⟩
  by_contra hn
  simp only [mem_union, mem_ofPred_eq, mem_iUnion, not_or, not_exists, not_and, not_lt, exists_prop] at hn
  obtain ⟨z, hz, hxz⟩ := hG2 x hx
  have e1 := hn.1 z hz x hxz
  have e2 := hn.2 z hz
  have e3 : √N ≤ √(N * (1 + t - s)) := Real.sqrt_le_sqrt (by nlinarith)
  have e4 := mul_le_mul_of_nonneg_left e3 hC
  have e5 : |H x ω| ≤ |H x ω - H z ω| + |H z ω| := by simpa using abs_add_le (H x ω - H z ω) (H z ω)
  rw [add_mul] at hxω
  linarith

/-- Lemma 2.1 (iii): the bound at one point. -/
theorem point_bound (K : Space d → ℝ) (hK : IsBandKernel K) (L : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W)
    (N : ℕ) (hN : 1 ≤ N) (k : ℕ) (hk : k ≤ N) (H : Space d → Ω → ℝ) (hH : IsBand P W K 0 k H) (x : Space d) :
    P {ω | √(2 * L) * errE N < |H x ω|} ≤ ENNReal.ofReal (2 / (N : ℝ) ^ L) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hl : 0 < Real.log (N + 2) := Real.log_pos (by linarith)
  refine (point_tail hK hW (Nat.cast_nonneg k) hH x (v := N) (by linarith) (by simpa using hk) (by unfold errE; positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
  unfold errE
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have h1 : -(2 * L * (N * Real.log (N + 2))) / (2 * (N : ℝ)) = -(L * Real.log (N + 2)) := by field_simp
  rw [h1, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by linarith), ← div_eq_mul_inv]
  gcongr
  linarith

end ThickPoints.Nc
