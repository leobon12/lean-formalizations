import ThickPoints.SkelRT6
import ThickPoints.LfOrder
import ThickPoints.LhKernels
import ThickPoints.StatementCheckKernel
import AlmostSureLFPP.NzrFinite

/-!
# L8c, the deterministic part: orders under errors `o(n)`, the potentials, from rational to real strengths

`g n z` stands for the sum of the two potentials.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open scoped NNReal ENNReal

namespace ThickPoints.Og

variable {d : ℕ}

theorem bandTime_nonneg (n : ℕ) : 0 ≤ bandTime n := mul_nonneg n.cast_nonneg (Real.log_pos one_lt_two).le

/-- A factor `e^{δ t_n}` for every `δ > 0` does not change the order. -/
theorem atMost_of_factor {D D' : ℕ → ℝ≥0∞} {c : ℝ} (h : RT6.AtMost D c)
    (hD : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, D' n ≤ ENNReal.ofReal (Real.exp (δ * bandTime n)) * D n) : RT6.AtMost D' c := by
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε), hD (ε / 2) (half_pos hε)] with n h1 h2
  refine h2.trans ((mul_le_mul_right h1 _).trans ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  exact le_of_eq (by congr 2; ring)

/-- Fields which differ on `V` by at most `δ t_n`, for every `δ > 0` and all large `n`, have distances of the same order. -/
theorem atMost_congr {ξ c : ℝ} (hξ : 0 < ξ) {f f' : ℕ → Space d → ℝ} {V : Set (Space d)} {x y : Space d}
    (h : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ z ∈ V, f' n z ≤ f n z + δ * bandTime n) (hf : RT6.AtMost (fun n => weightedDistanceIn ξ (f n) V x y) c) :
    RT6.AtMost (fun n => weightedDistanceIn ξ (f' n) V x y) c := by
  refine atMost_of_factor hf fun δ hδ => ?_
  filter_upwards [h (δ / ξ) (by positivity)] with n hn
  refine AlmostSureLFPP.Nzr.weightedDistanceIn_le_mul (fun z hz => ?_) x y
  have h1 := mul_le_mul_of_nonneg_left (hn z hz) hξ.le
  have h2 : ξ * (f n z + δ / ξ * bandTime n) = ξ * f n z + δ * bandTime n := by field_simp
  linarith

/-- A constant is at most `δ t_n` for large `n`. -/
theorem eventually_le_mul (M : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, M ≤ δ * bandTime n :=
  (Lf.tendsto_bandTime.const_mul_atTop hδ).eventually_ge_atTop M

/-- `n ≤ 2 t_n`. -/
theorem natCast_le (n : ℕ) : (n : ℝ) ≤ 2 * bandTime n := by
  have h1 : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2 := mul_le_mul_of_nonneg_left h1.le n.cast_nonneg
  rw [bandTime]; linarith

/-- From all rational to all real strengths, for potentials between `0` and `2 t_n`. -/
theorem atMost_real {ξ a : ℝ} (hξ : 0 < ξ) {f g : ℕ → Space d → ℝ} {V : Set (Space d)} {x y : Space d}
    (hg : ∀ n z, 0 ≤ g n z ∧ g n z ≤ 2 * bandTime n)
    (h : ∀ q : ℚ, RT6.AtMost (fun n => weightedDistanceIn ξ (fun z => -(f n z + q * g n z)) V x y) (-1 - ξ * min a q)) (β : ℝ) :
    RT6.AtMost (fun n => weightedDistanceIn ξ (fun z => -(f n z + β * g n z)) V x y) (-1 - ξ * min a β) := by
  intro ε hε
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show β < β + ε / (4 * ξ) by linarith [show 0 < ε / (4 * ξ) by positivity])
  filter_upwards [h q (ε / 2) (half_pos hε)] with n hn
  have ht := bandTime_nonneg n
  refine (AlmostSureLFPP.Nzr.weightedDistanceIn_le_mul (g := fun z => -(f n z + q * g n z)) (η := ε / 2 * bandTime n) (fun z _ => ?_) x y).trans ((mul_le_mul_right hn _).trans ?_)
  · obtain ⟨h0, h1⟩ := hg n z
    have h2 : ξ * ((q - β) * g n z) ≤ ξ * (ε / (4 * ξ) * (2 * bandTime n)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) h1 h0 (by positivity)) hξ.le
    have h3 : ξ * (ε / (4 * ξ) * (2 * bandTime n)) = ε / 2 * bandTime n := by field_simp; ring
    linarith
  · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h4 : ξ * min a β ≤ ξ * min a q := mul_le_mul_of_nonneg_left (min_le_min_left a hq.le) hξ.le
    have h5 := mul_le_mul_of_nonneg_right h4 ht
    linarith

/-- L5a for potentials between `0` and `t_n + M` on `V`: from all rational strengths `> a` to all real ones. -/
theorem atMost_all {ξ a M : ℝ} (hξ : 0 < ξ) {f g : ℕ → Space d → ℝ} {V : Set (Space d)} {x y : Space d}
    (hg : ∀ n z, 0 ≤ g n z ∧ g n z ≤ bandTime n + M)
    (h : ∀ q : ℚ, a < q → RT6.AtMost (fun n => weightedDistanceIn ξ (fun z => -(f n z + q * g n z)) V x y) (-1 - ξ * a)) (β : ℝ) :
    RT6.AtMost (fun n => weightedDistanceIn ξ (fun z => -(f n z + β * g n z)) V x y) (-1 - ξ * min a β) := by
  refine Lf.main_L5a (M := M) (fun β n => weightedDistanceIn ξ (fun z => -(f n z + β * g n z)) V x y) hξ (fun β lam n hl => ⟨?_, ?_⟩) h β
  · have := AlmostSureLFPP.Nzr.weightedDistanceIn_le_mul (ψ := ξ) (η := 0) (f := fun z => -(f n z + lam * g n z)) (g := fun z => -(f n z + β * g n z)) (U := V) (fun z _ => ?_) x y
    · rwa [Real.exp_zero, ENNReal.ofReal_one, one_mul] at this
    · have := mul_nonneg hξ.le (mul_nonneg (sub_nonneg.2 hl) (hg n z).1)
      linarith
  · refine AlmostSureLFPP.Nzr.weightedDistanceIn_le_mul (fun z _ => ?_) x y
    have := mul_le_mul_of_nonneg_left (hg n z).2 (mul_nonneg hξ.le (sub_nonneg.2 hl))
    linarith

/-! ### The potentials -/

/-- `C_n(z,x) + C_n(z,y)` for the kernel `K`; `insertion n x y z` is the case of the ball kernel. -/
def pot (K : Space d → ℝ) (n : ℕ) (x y z : Space d) : ℝ := bandCov K 0 n z x + bandCov K 0 n z y

variable {K K' : Space d → ℝ}

theorem pot_bounds (hK : IsBandKernel K) (n : ℕ) (x y z : Space d) : 0 ≤ pot K n x y z ∧ pot K n x y z ≤ 2 * bandTime n := by
  have h1 := Lh.bandCov_nonneg hK n z x
  have h2 := Lh.bandCov_nonneg hK n z y
  have h3 := Lh.bandCov_le_bandTime hK n z x
  have h4 := Lh.bandCov_le_bandTime hK n z y
  constructor <;> unfold pot <;> linarith

/-- For `x ≠ y` only one of the two potentials is large at `z`. -/
theorem pot_le (hK : IsBandKernel K) {x y : Space d} (hxy : x ≠ y) : ∃ M : ℝ, ∀ (n : ℕ) (z : Space d), pot K n x y z ≤ bandTime n + M := by
  have hr : 0 < ‖x - y‖ / 2 := by have := norm_pos_iff.2 (sub_ne_zero.2 hxy); positivity
  have key : ∀ (n : ℕ) (z w : Space d), ‖x - y‖ / 2 ≤ ‖z - w‖ → bandCov K 0 n z w ≤ max 0 (Real.log (1 / (‖x - y‖ / 2))) + Real.log 2 := fun n z w h => by
    have h0 := hr.trans_le h
    refine (Lh.bandCov_le_log hK n (sub_ne_zero.1 (norm_pos_iff.1 h0))).trans ?_
    gcongr
  refine ⟨max 0 (Real.log (1 / (‖x - y‖ / 2))) + Real.log 2, fun n z => ?_⟩
  unfold pot
  rcases le_total (‖x - y‖ / 2) ‖z - x‖ with h | h
  · linarith [key n z x h, Lh.bandCov_le_bandTime hK n z y]
  · have h1 : ‖x - y‖ ≤ ‖z - x‖ + ‖z - y‖ := by
      rw [← norm_neg (z - x), neg_sub]; simpa using norm_add_le (x - z) (z - y)
    linarith [key n z y (by linarith), Lh.bandCov_le_bandTime hK n z x]

/-- `ST2.continuous_bandCov` for every band kernel, by the same proof. -/
theorem continuous_bandCov (hK : IsBandKernel K) (n : ℕ) (x : Space d) : Continuous fun z : Space d => bandCov K 0 n z x := by
  have ha : (0 : ℝ) < 2 ^ (-(n : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have h1 : (fun z : Space d => bandCov K 0 n z x) = fun z => inner ℝ (HigherDimLFPP.bandVec K ((2 : ℝ) ^ (-(n : ℝ))) ((2 : ℝ) ^ (-(0 : ℝ))) z) (HigherDimLFPP.bandVec K ((2 : ℝ) ^ (-(n : ℝ))) ((2 : ℝ) ^ (-(0 : ℝ))) x) :=
    funext fun z => (ST.inner_bandVec hK ha _ z x).symm
  rw [h1]
  refine Continuous.inner ?_ continuous_const
  obtain ⟨ν, c, hν, hc0, hc⟩ := ST.exists_norm_sub_sq_le hK ha ((2 : ℝ) ^ (-(0 : ℝ)))
  refine continuous_iff_continuousAt.2 fun z₀ => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h2 : Tendsto (fun z : Space d => √(c * ‖z - z₀‖ ^ (2 * ν))) (𝓝 z₀) (𝓝 0) := by
    have h3 : Continuous fun z : Space d => √(c * ‖z - z₀‖ ^ (2 * ν)) :=
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.rpow_const fun _ => Or.inr (by positivity))).sqrt
    have h4 := h3.tendsto z₀
    simpa [Real.zero_rpow (by positivity : 2 * ν ≠ 0)] using h4
  exact squeeze_zero (fun _ => norm_nonneg _) (fun z => Real.le_sqrt_of_sq_le (hc z z₀)) h2

theorem continuous_pot (hK : IsBandKernel K) (n : ℕ) (x y : Space d) : Continuous (pot K n x y) := (continuous_bandCov hK n x).add (continuous_bandCov hK n y)

/-- Another kernel in the potentials does not change the order. -/
theorem atMost_kernel (hK : IsBandKernel K) (hK' : IsBandKernel K') {ξ c : ℝ} (hξ : 0 < ξ) {f : ℕ → Space d → ℝ} {V : Set (Space d)} {x y : Space d} {β : ℝ}
    (h : RT6.AtMost (fun n => weightedDistanceIn ξ (fun z => -(f n z + β * pot K n x y z)) V x y) c) :
    RT6.AtMost (fun n => weightedDistanceIn ξ (fun z => -(f n z + β * pot K' n x y z)) V x y) c := by
  obtain ⟨M, hM⟩ := Lh.abs_bandCov_sub_le hK hK'
  refine atMost_congr hξ (fun δ hδ => ?_) h
  filter_upwards [eventually_le_mul (|β| * (2 * M)) hδ] with n hn z _
  have h1 : |pot K n x y z - pot K' n x y z| ≤ 2 * M := by
    have h2 := abs_le.1 (hM n x z)
    have h3 := abs_le.1 (hM n y z)
    unfold pot
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h4 : β * (pot K n x y z - pot K' n x y z) ≤ |β| * (2 * M) :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)))
  linarith

end ThickPoints.Og
