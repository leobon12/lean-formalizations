import ThickPoints.LhPotential
import ThickPoints.LhPath
import ThickPoints.StatementCheckBall

/-!
# Step L5b: lower bounds for the inserted distances, all `β` at once

`lower_bound_kernel` is the statement for the potentials of any band kernel `K`; `main_L5b` is the case of the ball kernel.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open HigherDimLQGMetric.DGZ (acrossDist)
open HigherDimLFPP.DGZ (cbox)
open scoped unitInterval NNReal ENNReal

namespace ThickPoints.Lh

variable {d : ℕ} {K : Space d → ℝ}

theorem bandTime_nonneg (n : ℕ) : 0 ≤ bandTime n := mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg one_le_two)

theorem tendsto_bandTime : Tendsto bandTime atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos one_lt_two)

theorem exp_neg_bandTime (n : ℕ) : Real.exp (-bandTime n) = (2 : ℝ)⁻¹ ^ n := by
  rw [bandTime, Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos, inv_pow]

theorem AtLeast.mono {D : ℕ → ℝ≥0∞} {c c' : ℝ} (h : AtLeast D c) (hc : c' ≤ c) : AtLeast D c' := fun ε hε => (h ε hε).mono fun n hn =>
  (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (bandTime_nonneg n)))).trans hn

/-- A bounded factor does not change the order. -/
theorem AtLeast.of_factor {D E : ℕ → ℝ≥0∞} {c B : ℝ} (h : AtLeast D c) (hE : ∀ᶠ n in atTop, ENNReal.ofReal (Real.exp (-B)) * D n ≤ E n) : AtLeast E c := by
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε), hE, tendsto_bandTime.eventually_ge_atTop (B / (ε / 2))] with n h1 h2 h3
  refine le_trans ?_ ((mul_le_mul' le_rfl h1).trans h2)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h4 := (div_le_iff₀ (half_pos hε)).1 h3
  nlinarith

/-- **L5b for the potentials of any band kernel.** -/
theorem lower_bound_kernel (hK : IsBandKernel K) {ξ a ρ : ℝ} {x y : Space d} (f : ℕ → Space d → ℝ) (hξ : 0 < ξ) (hρ : 0 < ρ) (hy : y ∉ cbox x (2 * ρ)) (hf : ∀ n, Continuous (f n))
    (hsmall : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ z, ‖z - x‖ ≤ (2 : ℝ)⁻¹ ^ n → |f n z| ≤ δ * n)
    (hacross : AtLeast (fun n => ENNReal.ofReal (acrossDist ξ (fun z => -f n z) x (2 * ρ) ρ)) (-1 - ξ * a)) (β : ℝ) (U : Set (Space d)) :
    AtLeast (fun n => passageDist ξ (fun z => f n z + β * (bandCov K 0 n z x + bandCov K 0 n z y)) (pathsBetween {x} {y} U)) (-1 - ξ * min a β) := by
  have h2ρ : 0 < 2 * ρ := by linarith
  obtain ⟨M, hM⟩ := main_L4 K hK 1 zero_le_one
  -- the potential of a pole at distance at least `s`
  have hfar : ∀ s : ℝ, 0 < s → ∀ (n : ℕ) (p z : Space d), s ≤ ‖z - p‖ → bandCov K 0 n z p ≤ max 0 (Real.log (1 / s)) + M := by
    intro s hs n p z hz
    have hpos : 0 < ‖z - p‖ := hs.trans_le hz
    have h1 := (hM n p z).2.2.1 (sub_ne_zero.1 (norm_pos_iff.1 hpos))
    have h2 : Real.log (1 / ‖z - p‖) ≤ Real.log (1 / s) := Real.log_le_log (by positivity) (one_div_le_one_div_of_le hs hz)
    linarith [max_le_max_left 0 h2]
  have hsupy : 2 * ρ < supDist x y := not_le.1 fun h => hy ((supDist_le_iff h2ρ.le).1 h)
  have hxy : 2 * ρ < ‖y - x‖ := hsupy.trans_le (supDist_le_norm x y)
  -- the first bound: the crossing of the shell
  have hA : AtLeast (fun n => passageDist ξ (fun z => f n z + β * (bandCov K 0 n z x + bandCov K 0 n z y)) (pathsBetween {x} {y} U)) (-1 - ξ * a) := by
    set s := supDist x y - 2 * ρ with hs
    have hs0 : 0 < s := sub_pos.2 hsupy
    set B := (max 0 (Real.log (1 / ρ)) + M) + (max 0 (Real.log (1 / s)) + M) with hB
    refine hacross.of_factor (B := ξ * (|β| * B)) (Eventually.of_forall fun n => ?_)
    refine le_iInf₂ fun P hP => ?_
    have hP0 : P 0 = x := hP.1
    have hP1 : P 1 = y := hP.2.1
    rw [← neg_mul]
    refine acrossDist_le_passageLength hξ (g := fun z => β * (bandCov K 0 n z x + bandCov K 0 n z y)) (hf n) hρ (by linarith) (fun z hz hzx => ?_) P hP0 (by rwa [hP1])
    have hzy : s ≤ ‖z - y‖ := by
      have h1 : supDist x z ≤ 2 * ρ := (supDist_le_iff h2ρ.le).2 hz
      have h2 : supDist x y ≤ supDist z y + supDist x z := norm_sub_le_norm_sub_add_norm_sub _ _ _
      have h3 := supDist_le_norm z y
      rw [norm_sub_rev] at h3
      linarith
    have h1 := hfar ρ hρ n x z hzx
    have h2 := hfar s hs0 n y z hzy
    have h3 := (hM n x z).1
    have h4 := (hM n y z).1
    calc β * (bandCov K 0 n z x + bandCov K 0 n z y) ≤ |β| * (bandCov K 0 n z x + bandCov K 0 n z y) := mul_le_mul_of_nonneg_right (le_abs_self β) (by linarith)
      _ ≤ |β| * B := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg β)
  -- the second bound: the ball of radius `r_n` about `x`
  have hBd : AtLeast (fun n => passageDist ξ (fun z => f n z + β * (bandCov K 0 n z x + bandCov K 0 n z y)) (pathsBetween {x} {y} U)) (-1 - ξ * β) := by
    intro ε hε
    set B := max 0 (Real.log (1 / ρ)) + |M| with hB
    have hB0 : 0 ≤ B := add_nonneg (le_max_left _ _) (abs_nonneg M)
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hrad : ∀ᶠ n : ℕ in atTop, (2 : ℝ)⁻¹ ^ n ≤ ρ := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually_le_const hρ
    filter_upwards [hsmall (ε / 2 * Real.log 2 / ξ) (by positivity), hrad, tendsto_bandTime.eventually_ge_atTop (ξ * (|β| * B) / (ε / 2))] with n h1 h2 h3
    refine le_iInf₂ fun P hP => ?_
    have hP0 : P 0 = x := hP.1
    have hP1 : P 1 = y := hP.2.1
    refine le_trans ?_ (ball_le_passageLength hξ (m := ε / 2 * Real.log 2 / ξ * n + (β * bandTime n + |β| * B)) (half_pow_pos n).le (fun z hz => ?_) P hP0 (by rw [hP1]; linarith))
    · rw [← exp_neg_bandTime, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have h4 := (div_le_iff₀ (half_pos hε)).1 h3
      have h5 : ξ * (ε / 2 * Real.log 2 / ξ * n) = ε / 2 * bandTime n := by rw [bandTime]; field_simp
      nlinarith
    · have h4 := (abs_le.1 (h1 z hz)).2
      have hzy : ρ ≤ ‖z - y‖ := by
        have : ‖y - x‖ ≤ ‖z - y‖ + ‖z - x‖ := by rw [norm_sub_rev z y]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        linarith
      have h5 := (hM n x z).2.1
      have h6 := (hM n x z).2.2.2 n le_rfl (by rwa [one_mul])
      have h7 := hfar ρ hρ n y z hzy
      have h8 := (hM n y z).1
      have h9 : |bandCov K 0 n z x + bandCov K 0 n z y - bandTime n| ≤ B := by
        rw [abs_le]
        constructor
        · linarith [le_max_left 0 (Real.log (1 / ρ)), le_abs_self M]
        · linarith [le_abs_self M]
      have h10 : β * (bandCov K 0 n z x + bandCov K 0 n z y - bandTime n) ≤ |β| * B :=
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h9 (abs_nonneg β))
      linarith
  rcases le_total a β with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

/-- **L5b.** -/
theorem main_L5b : StL5b := fun _ _ _ _ _ _ f hξ hρ hy hf hsmall hacross β U =>
  lower_bound_kernel ST.isBandKernel_ballKernel f hξ hρ hy hf hsmall hacross β U

end ThickPoints.Lh
