import ThickPoints.SkelX
import ThickPoints.StatementCheckHeight
import ThickPoints.StatementCheckKernel
import ThickPoints.StatementCheckBall
import GaussianLQG.Probability.Gaussian

/-!
# S4: the slope is at most `√(2(d-1))`

A crossing ends on `∂Q_2`. Every point of `∂Q_2` is within `√d 2^{-n}` of a point of the grid `2^{-n} ℤ^d` on `∂Q_2`; there are at most `C 2^{(d-1)n}` of them, and
`P(H_n(y) ≥ c t_n) ≤ e^{-c² t_n/2}`. For `c > √(2(d-1))` the sum over `n` converges, so almost surely `H_n ≤ c t_n` on the grid for large `n`, and `H_n ≤ c t_n + o(n)` on `∂Q_2`.

* `ae_eventually_grid`: the bound on the grid, without any hypothesis on another step.
* `ae_eventually_sphere`, `ae_eventually_annularHeight`: on `∂Q_2` and for `A_n`, from `StF8as`.
* `main_S4`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open HigherDimLFPP (bandVec)
open scoped unitInterval ENNReal NNReal RealInnerProductSpace

namespace ThickPoints.Nj

variable {d : ℕ}

section Law
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {K : Space d → ℝ}

/-- `H_n(x)` is a centered Gaussian variable of variance `t_n = n log 2`. -/
theorem hasLaw_band (hK : IsBandKernel K) (hW : IsWhiteNoise P W) {H : ℕ → Space d → Ω → ℝ} (hH : IsBandSequence P W K H) (n : ℕ) (x : Space d) :
    HasLaw (H n x) (gaussianReal 0 (n * Real.log 2).toNNReal) P := by
  have h1 := hW.hasLaw_single (bandVec K (2 ^ (-(n : ℝ))) (2 ^ (-(0 : ℝ))) x)
  have h2 : ‖bandVec K (2 ^ (-(n : ℝ))) (2 ^ (-(0 : ℝ))) x‖ ^ 2 = n * Real.log 2 := by
    have := ST.bandCov_self hK (Nat.cast_nonneg n : (0 : ℝ) ≤ n) x
    rw [sub_zero] at this
    rw [← real_inner_self_eq_norm_sq, ST.inner_bandVec hK (Real.rpow_pos_of_pos two_pos _), ← this]
    rfl
  rw [h2] at h1
  exact h1.congr ((hH n).ae_eq x)

/-- `P(H_n(x) ≥ c t_n) ≤ e^{-c² t_n/2}`. -/
theorem tail_band (hK : IsBandKernel K) (hW : IsWhiteNoise P W) {H : ℕ → Space d → Ω → ℝ} (hH : IsBandSequence P W K H) (n : ℕ) (x : Space d) {c : ℝ} (hc : 0 ≤ c) :
    P {ω | c * (n * Real.log 2) ≤ H n x ω} ≤ ENNReal.ofReal (Real.exp (-(c ^ 2 / 2 * (n * Real.log 2)))) := by
  have := hW.isProbabilityMeasure
  have ht : 0 ≤ n * Real.log 2 := mul_nonneg n.cast_nonneg (Real.log_pos one_lt_two).le
  have h := GaussianLQG.measureReal_le_le_of_hasLaw_gaussianReal (hasLaw_band hK hW hH n x) (mul_nonneg hc ht)
  rw [Real.coe_toNNReal _ ht] at h
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (h.trans_eq (congrArg Real.exp ?_))
  rcases eq_or_ne (n * Real.log 2) 0 with h0 | h0
  · simp [h0]
  · field_simp

end Law

/-! ### The grid on `∂Q_2` -/

/-- The point `2^{-n} z`. -/
def gridPt (n : ℕ) (z : Fin d → ℤ) : Space d := WithLp.toLp 2 fun i => (2 : ℝ)⁻¹ ^ n * z i

/-- The integer points `z` with `|z_i| ≤ 2^{n+1}` for all `i`, and equality for one `i`. -/
def gridSet (d n : ℕ) : Finset (Fin d → ℤ) :=
  (Finset.univ ×ˢ ({2 ^ (n + 1), -2 ^ (n + 1)} : Finset ℤ)).biUnion fun p : Fin d × ℤ =>
    Fintype.piFinset fun i => if i = p.1 then {p.2} else Finset.Icc (-2 ^ (n + 1) : ℤ) (2 ^ (n + 1))

theorem card_gridSet (d n : ℕ) : ((gridSet d n).card : ℝ) ≤ 2 * d * 5 ^ (d - 1) * (2 ^ (d - 1)) ^ n := by
  have h1 : ∀ p ∈ (Finset.univ ×ˢ ({2 ^ (n + 1), -2 ^ (n + 1)} : Finset ℤ) : Finset (Fin d × ℤ)),
      (Fintype.piFinset fun i => if i = p.1 then {p.2} else Finset.Icc (-2 ^ (n + 1) : ℤ) (2 ^ (n + 1))).card ≤ (5 * 2 ^ n) ^ (d - 1) := by
    intro p _
    rw [Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ p.1), ite_eq_left rfl, Finset.card_singleton, one_mul]
    have h2 : (Finset.Icc (-2 ^ (n + 1) : ℤ) (2 ^ (n + 1))).card ≤ 5 * 2 ^ n := by
      rw [Int.card_Icc, Int.toNat_le]
      have : (1 : ℤ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      push_cast
      rw [pow_succ]; linarith
    refine (Finset.prod_le_pow_card _ _ (5 * 2 ^ n) fun i hi => ?_).trans_eq ?_
    · rw [ite_eq_right (Finset.ne_of_mem_erase hi)]; exact h2
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have h3 := Finset.card_biUnion_le_card_mul _ _ _ h1
  have h4 : (Finset.univ ×ˢ ({2 ^ (n + 1), -2 ^ (n + 1)} : Finset ℤ) : Finset (Fin d × ℤ)).card ≤ d * 2 := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ Finset.card_le_two
  have h5 : (gridSet d n).card ≤ d * 2 * (5 * 2 ^ n) ^ (d - 1) := h3.trans (Nat.mul_le_mul_right _ h4)
  calc ((gridSet d n).card : ℝ) ≤ ((d * 2 * (5 * 2 ^ n) ^ (d - 1) : ℕ) : ℝ) := by exact_mod_cast h5
    _ = _ := by push_cast; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm n]; ring

/-- Every point of `∂Q_2` is near a grid point. -/
theorem exists_grid_near (n : ℕ) {x : Space d} (hx : x ∈ frontier (cube 2)) : ∃ z ∈ gridSet d n, ‖x - gridPt n z‖ ≤ d * (2 : ℝ)⁻¹ ^ n := by
  obtain ⟨h1, i₀, h2⟩ := (ST.mem_frontier_cube two_pos).1 hx
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hb : ∀ i, ⌊2 ^ n * x i⌋ ∈ Finset.Icc (-2 ^ (n + 1) : ℤ) (2 ^ (n + 1)) := fun i => by
    obtain ⟨h3, h4⟩ := abs_le.1 (h1 i)
    refine Finset.mem_Icc.2 ⟨Int.le_floor.2 ?_, ?_⟩
    · push_cast; rw [pow_succ]; nlinarith
    · have : (⌊2 ^ n * x i⌋ : ℝ) ≤ ((2 ^ (n + 1) : ℤ) : ℝ) := (Int.floor_le _).trans (by push_cast; rw [pow_succ]; nlinarith)
      exact_mod_cast this
  refine ⟨fun i => ⌊2 ^ n * x i⌋, ?_, ?_⟩
  · refine Finset.mem_biUnion.2 ⟨(i₀, ⌊2 ^ n * x i₀⌋), Finset.mem_product.2 ⟨Finset.mem_univ _, ?_⟩, Fintype.mem_piFinset.2 fun i => ?_⟩
    · rcases (abs_eq two_pos.le).1 h2 with h | h
      · have : (2 : ℝ) ^ n * x i₀ = ((2 ^ (n + 1) : ℤ) : ℝ) := by rw [h]; push_cast; ring
        simp only [this, Int.floor_intCast, Finset.mem_insert, true_or]
      · have : (2 : ℝ) ^ n * x i₀ = ((-2 ^ (n + 1) : ℤ) : ℝ) := by rw [h]; push_cast; ring
        simp only [this, Int.floor_intCast, Finset.mem_insert, Finset.mem_singleton, or_true]
    · by_cases h : i = i₀
      · subst h; simp
      · simp only [h, ite_false]; exact hb i
  · have hc : ∀ i, ‖(x - gridPt n fun i => ⌊2 ^ n * x i⌋) i‖ ≤ (2 : ℝ)⁻¹ ^ n := fun i => by
      change |x i - (2 : ℝ)⁻¹ ^ n * (⌊2 ^ n * x i⌋ : ℝ)| ≤ _
      have h3 : x i - (2 : ℝ)⁻¹ ^ n * (⌊2 ^ n * x i⌋ : ℝ) = (2 : ℝ)⁻¹ ^ n * Int.fract (2 ^ n * x i) := by
        rw [Int.fract, mul_sub, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]
      rw [h3, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2⁻¹ ^ n), abs_of_nonneg (Int.fract_nonneg _)]
      exact mul_le_of_le_one_right (by positivity) (Int.fract_lt_one _).le
    have hr : (0 : ℝ) ≤ 2⁻¹ ^ n := by positivity
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
    refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hc i) 2).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast Nat.le_self_pow two_ne_zero d

section AlmostSure
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {K : Space d → ℝ}

/-- **Almost surely `H_n < c t_n` at all grid points of `∂Q_2` for large `n`**, for `c > √(2(d-1))`. -/
theorem ae_eventually_grid (hd : 1 ≤ d) (hK : IsBandKernel K) (hW : IsWhiteNoise P W) {H : ℕ → Space d → Ω → ℝ} (hH : IsBandSequence P W K H) {c : ℝ} (hc : √(2 * ((d : ℝ) - 1)) < c) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ z ∈ gridSet d n, H n (gridPt n z) ω < c * (n * Real.log 2) := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc0 : 0 ≤ c := (Real.sqrt_nonneg _).trans hc.le
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hc2 : 2 * ((d : ℝ) - 1) < c ^ 2 := (Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt hc)).1 hc
  let θ : ℝ := Real.exp (-((c ^ 2 / 2 - (d - 1)) * Real.log 2))
  have hθ1 : θ < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos (by linarith) hlog))
  have hterm : ∀ n : ℕ, (2 ^ (d - 1)) ^ n * Real.exp (-(c ^ 2 / 2 * (n * Real.log 2))) = θ ^ n := fun n => by
    have h2 : (2 : ℝ) ^ (d - 1) = Real.exp ((d - 1) * Real.log 2) := by
      rw [mul_comm, ← Real.rpow_def_of_pos two_pos, ← Real.rpow_natCast, Nat.cast_sub hd, Nat.cast_one]
    rw [h2, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; ring
  have hsum : Summable fun n : ℕ => 2 * d * 5 ^ (d - 1) * θ ^ n := (summable_geometric_of_lt_one (Real.exp_nonneg _) hθ1).mul_left _
  have hbad : ∀ n : ℕ, P {ω | ∃ z ∈ gridSet d n, c * (n * Real.log 2) ≤ H n (gridPt n z) ω} ≤ ENNReal.ofReal (2 * d * 5 ^ (d - 1) * θ ^ n) := fun n => by
    have h1 : {ω | ∃ z ∈ gridSet d n, c * (n * Real.log 2) ≤ H n (gridPt n z) ω} = ⋃ z ∈ gridSet d n, {ω | c * (n * Real.log 2) ≤ H n (gridPt n z) ω} := by ext; simp
    rw [h1]
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun z _ => tail_band hK hW hH n (gridPt n z) hc0).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← hterm, ← mul_assoc (2 * (d : ℝ) * 5 ^ (d - 1))]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (card_gridSet d n) (Real.exp_nonneg _))
  have hfin : ∑' n : ℕ, P {ω | ∃ z ∈ gridSet d n, c * (n * Real.log 2) ≤ H n (gridPt n z) ω} ≠ ∞ :=
    ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hbad)
  filter_upwards [ae_eventually_notMem hfin] with ω hω
  filter_upwards [hω] with n hn z hz
  by_contra h
  exact hn ⟨z, hz, not_lt.1 h⟩

end AlmostSure

end ThickPoints.Nj
