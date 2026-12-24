import ThickPoints.OpOsc

/-!
# Step D13a, second part: the two almost sure facts

`ae_osc`: on the cube `[-R,R]^d` the band `H_n` differs from its value at the next point of the grid of mesh `2^{-n}` by at most `η n`, for all large `n`.
`ae_summable`: `Σ_n #{c in the grid : H_n(c) ≥ b t_n} 2^{-ns} < ∞` for `s > d - b²/2`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open PositiveQMetric
open HigherDimLFPP (bandVec IsBandVersion)
open HigherDimLFPP.Osc
open scoped ENNReal RealInnerProductSpace

namespace ThickPoints.Op

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {K : Space d → ℝ} {H : ℕ → Space d → Ω → ℝ}

/-- The points of the grid of mesh `2^{-n}` in the cube `[-R,R]^d`. -/
def net (d R n : ℕ) : Finset (Space d) := grid 0 (R : ℝ) ((1 / 2 : ℝ) ^ n)

/-- The grid point of the cell of `x`. -/
def toNet (R n : ℕ) (x : Space d) : Space d := gridOf 0 (R : ℝ) ((1 / 2 : ℝ) ^ n) x

theorem toNet_mem {R n : ℕ} {x : Space d} (hx : x ∈ box 0 (R : ℝ)) : toNet R n x ∈ net d R n := gridOf_mem_grid 0 (by positivity) hx

theorem dist_toNet {R n : ℕ} {x : Space d} (hx : x ∈ box 0 (R : ℝ)) : dist x (toNet R n x) ≤ √(d : ℝ) * (1 / 2 : ℝ) ^ n := by
  rw [dist_eq_norm]; exact norm_sub_gridOf_le 0 (by positivity) hx

theorem card_net_le (d R n : ℕ) : ((net d R n).card : ℝ) ≤ (2 * R + 1) ^ d * Real.exp (d * (n * Real.log 2)) := by
  have h1 := card_grid_le (d := d) 0 (Nat.cast_nonneg R) (a := (1 / 2 : ℝ) ^ n) (by positivity)
  have h2 : Real.exp (d * (n * Real.log 2)) = ((2 : ℝ) ^ n) ^ d := by
    rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log two_pos]
  have h3 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  rw [h2, ← mul_pow]
  refine h1.trans (pow_le_pow_left₀ (by positivity) ?_ d)
  rw [one_div, inv_pow, div_inv_eq_mul, add_mul, one_mul]
  linarith

theorem isBand' (hH : IsBandSequence P W K H) (n : ℕ) : IsBandVersion P W K ((1 / 2 : ℝ) ^ n) 1 (H n) := by
  have h := hH n
  unfold IsBand at h
  rwa [neg_zero, Real.rpow_zero, Real.rpow_neg zero_le_two, Real.rpow_natCast, ← inv_pow, ← one_div] at h

theorem summable_gauss (D : ℝ) {c : ℝ} (hc : 0 < c) : Summable fun n : ℕ => Real.exp (D * n) * Real.exp (-(c * (n : ℝ) ^ 2)) := by
  refine Summable.of_norm_bounded_eventually_nat (g := fun n : ℕ => Real.exp (-1) ^ n) (summable_geometric_of_lt_one (Real.exp_pos _).le (by rw [Real.exp_lt_one_iff]; norm_num)) ?_
  obtain ⟨N, hN⟩ := exists_nat_ge ((D + 1) / c)
  filter_upwards [eventually_ge_atTop N] with n hn
  have h1 : (D + 1) / c ≤ n := hN.trans (by exact_mod_cast hn)
  rw [div_le_iff₀ hc] at h1
  rw [Real.norm_of_nonneg (by positivity), ← Real.exp_add, ← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  nlinarith [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) n)]

/-- **Oscillation `o(n)` at the scale `2^{-n}`**, almost surely, on every cube: (2.1) in the form needed here. -/
theorem ae_osc (hd : 1 ≤ d) (hK : IsBandKernel K) {C : ℝ} (hC0 : 0 < C) (hC : LinearModulus K C) (hW : IsWhiteNoise P W) (hH : IsBandSequence P W K H) (R : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ x ∈ box (0 : Space d) R, |H n x ω - H n (toNet R n x) ω| ≤ η * n := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set c₀ : ℝ := chainC d C (√(d : ℝ))
  set M : ℝ := √(d : ℝ) * C
  have hM : 0 < M := by positivity
  let E : ℕ → Set Ω := fun n => ⋃ g ∈ net d R n, {ω | ∃ z ∈ closedBall g (√(d : ℝ) * (1 / 2 : ℝ) ^ n), c₀ + η / 2 * n < |H n z ω - H n g ω|}
  have hE : ∀ n, P (E n) ≤ ENNReal.ofReal ((2 * R + 1) ^ d * 2 * (Real.exp (d * Real.log 2 * n) * Real.exp (-(η ^ 2 / (8 * M) * (n : ℝ) ^ 2)))) := fun n => by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun g _ =>
      block_tail hW (by positivity) (isBand' hH n) hC0.le (fun z w => norm_sub_sq_le hK hC (by positivity) 1 z w) g (Real.sqrt_nonneg _) (by positivity)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (card_net_le d R n) (by positivity)).trans_eq ?_)
    have e1 : -(η / 2 * n) ^ 2 / (2 * (√(d : ℝ) * C)) = -(η ^ 2 / (8 * M) * (n : ℝ) ^ 2) := by
      change _ / (2 * M) = _
      field_simp
      ring
    rw [e1, show (d : ℝ) * (n * Real.log 2) = d * Real.log 2 * n by ring]
    ring
  have hsum : ∑' n, P (E n) ≠ ∞ :=
    ne_top_of_le_ne_top ((summable_gauss (d * Real.log 2) (by positivity : 0 < η ^ 2 / (8 * M))).mul_left ((2 * R + 1 : ℝ) ^ d * 2)).tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hE)
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨N, hN⟩ := exists_nat_ge (c₀ / (η / 2))
  filter_upwards [hω, eventually_ge_atTop N] with n hn hnN x hx
  by_contra hlt
  have h1 : c₀ / (η / 2) ≤ n := hN.trans (by exact_mod_cast hnN)
  rw [div_le_iff₀ (by positivity)] at h1
  exact hn (mem_biUnion (toNet_mem hx) ⟨x, mem_closedBall.2 (dist_toNet hx), by linarith [not_le.1 hlt]⟩)

/-- One point: `P(H_n(x) ≥ b t_n) ≤ e^{-b² t_n/2}`. -/
theorem tail_point (hK : IsBandKernel K) (hW : IsWhiteNoise P W) (hH : IsBandSequence P W K H) (n : ℕ) (x : Space d) {b : ℝ} (hb : 0 ≤ b) :
    P {ω | b * bandTime n ≤ H n x ω} ≤ ENNReal.ofReal (Real.exp (-(b ^ 2 / 2 * bandTime n))) := by
  have := hW.isProbabilityMeasure
  have hl := (hH n).hasLaw hW x
  have hv : ‖bandVec K ((2 : ℝ) ^ (-(n : ℝ))) (2 ^ (-(0 : ℝ))) x‖ ^ 2 = bandTime n := by
    rw [← real_inner_self_eq_norm_sq, ST.inner_bandVec hK (Real.rpow_pos_of_pos two_pos _)]
    exact (ST.bandCov_self hK (Nat.cast_nonneg n) x).trans (by rw [sub_zero, bandTime])
  have hi : Integrable (fun ω => Real.exp (b * H n x ω)) P := by
    have h2 := integrable_exp_mul_gaussianReal (μ := 0) (v := (‖bandVec K ((2 : ℝ) ^ (-(n : ℝ))) (2 ^ (-(0 : ℝ))) x‖ ^ 2).toNNReal) b
    rw [← hl.map_eq] at h2
    exact h2.comp_aemeasurable hl.aemeasurable
  have h1 := measure_ge_le_exp_mul_mgf (μ := P) (X := H n x) (b * bandTime n) hb hi
  rw [mgf_gaussianReal hl b, Real.coe_toNNReal _ (sq_nonneg _), hv, ← Real.exp_add] at h1
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (h1.trans_eq ?_)
  congr 1; ring

open Classical in
/-- The grid points where `H_n` is high. -/
def high (H : ℕ → Space d → Ω → ℝ) (R : ℕ) (b : ℝ) (ω : Ω) (n : ℕ) : Finset (Space d) := (net d R n).filter fun c => b * bandTime n ≤ H n c ω

/-- **First moment**: the number of high grid points is almost surely summable against `2^{-ns}`, `s > d - b²/2`. -/
theorem ae_summable (hK : IsBandKernel K) (hW : IsWhiteNoise P W) (hH : IsBandSequence P W K H) (R : ℕ) {b s : ℝ} (hb : 0 ≤ b) (hs : d - b ^ 2 / 2 < s) :
    ∀ᵐ ω ∂P, Summable fun n => ((high H R b ω n).card : ℝ) * ((1 / 2 : ℝ) ^ n) ^ s := by
  classical
  let w : ℕ → ℝ := fun n => ((1 / 2 : ℝ) ^ n) ^ s
  have hw0 : ∀ n, 0 ≤ w n := fun n => by positivity
  have hw : ∀ n, w n = Real.exp (-(s * bandTime n)) := fun n => by
    have : (1 / 2 : ℝ) ^ n = Real.exp (-(bandTime n)) := by
      rw [Real.exp_neg, bandTime, Real.exp_nat_mul, Real.exp_log two_pos, one_div, inv_pow]
    simp only [w]
    rw [this, ← Real.exp_mul]
    congr 1; ring
  have hm : ∀ n c, MeasurableSet {ω | b * bandTime n ≤ H n c ω} := fun n c => measurableSet_le measurable_const ((hH n).measurable c)
  let f : ℕ → Ω → ℝ≥0∞ := fun n ω => ∑ c ∈ net d R n, {ω | b * bandTime n ≤ H n c ω}.indicator (fun _ => ENNReal.ofReal (w n)) ω
  have hfm : ∀ n, Measurable (f n) := fun n => Finset.measurable_sum _ fun c _ => measurable_const.indicator (hm n c)
  have hf : ∀ n ω, f n ω = ENNReal.ofReal (((high H R b ω n).card : ℝ) * w n) := fun n ω => by
    simp only [f, high, indicator_apply, mem_ofPred_eq]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  let q : ℝ := Real.exp ((d - b ^ 2 / 2 - s) * Real.log 2)
  have hq : q < 1 := by
    rw [Real.exp_lt_one_iff]; exact mul_neg_of_neg_of_pos (by linarith) (Real.log_pos one_lt_two)
  have hint : ∀ n, ∫⁻ ω, f n ω ∂P ≤ ENNReal.ofReal ((2 * R + 1) ^ d * q ^ n) := fun n => by
    simp only [f]
    rw [lintegral_finsetSum _ fun c _ => measurable_const.indicator (hm n c)]
    simp only [lintegral_indicator_const (hm n _)]
    refine (Finset.sum_le_sum fun c _ => mul_le_mul_right (tail_point hK hW hH n c hb) _).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (hw0 n), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (card_net_le d R n) (mul_nonneg (hw0 n) (Real.exp_pos _).le)).trans_eq ?_)
    rw [hw, mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]
    congr 2
    rw [bandTime]; ring
  have hfin : ∫⁻ ω, ∑' n, f n ω ∂P ≠ ∞ := by
    rw [lintegral_tsum fun n => (hfm n).aemeasurable]
    exact ne_top_of_le_ne_top ((summable_geometric_of_lt_one (Real.exp_pos _).le hq).mul_left ((2 * R + 1 : ℝ) ^ d)).tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hint)
  filter_upwards [ae_lt_top (Measurable.tsum hfm) hfin] with ω hω
  refine (ENNReal.summable_toReal hω.ne).congr fun n => ?_
  rw [hf, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (hw0 n))]

end ThickPoints.Op
