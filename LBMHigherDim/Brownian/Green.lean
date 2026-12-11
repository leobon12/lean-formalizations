import LBMHigherDim.Brownian.StrongMarkov
import LBMHigherDim.Prototype.PCAF
import ParameterizedWalk.Brownian.BallGreenFunction

/-!
# The Green function `G_R` of `½Δ` on the ball `B(0,R)` (blueprint L2, Lemma L2.6)

The prototype's `greenBall d R` is `2 · ballGreen d 0 R` inside the ball (ParameterizedWalk's Green function of `−Δ`;
R2-L2#11), `∞` on the diagonal inside the ball and `0` outside.

* `lintegral_occupationIntegral_bm`: `E_x ∫_0^{τ_U} g(B_s) ds = 2 · E^{PW}_x ∫_0^{τ_U} g(B^{(2)}_s) ds` (speed change);
* `lintegral_occupation_greenBall`: **L2.6 (d)**, the occupation formula `E_x ∫_0^{τ_R} f(B_s) ds = ∫ G_R(x,y) f(y) dy`;
* `ballReflectionSq_zero_sub`, `ballReflectionSq_zero_eq`, `greenBall_symm`, `continuousOn_greenBall`: **L2.6 (a)**;
* `exists_greenBall_le`: **L2.6 (b)**, `G_R(x,y) ≤ C φ_d(|x−y|)`;
* `exists_abs_greenBall_sub_le`: **L2.6 (c)**, the Lipschitz bound away from the pole.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-! ### (d) The occupation formula -/

theorem pathExitTime_pathFrom (U : Set (Euc d)) (x : Euc d) (w : BrownianPath d) :
    pathExitTime U (GMCTilings.pathFrom x w) = 2 * pathExitTime U (startAt x w) := by
  rw [pathExitTime_startAt]
  simp only [pathExitTime, continuousExitTime, GMCTilings.pathFrom_apply]
  exact (Equiv.subtypeEquivRight fun t => by simp).iInf_congr fun t => rfl

/-- `∫_0^∞ F(t/2) dt = 2 ∫_0^∞ F(u) du` on `(0, ∞)`. -/
theorem setLIntegral_Ioi_comp_half (F : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ), F (t / 2) = 2 * ∫⁻ u in Ioi (0 : ℝ), F u := by
  have hh : (1 / 2 : ℝ) ≠ 0 := by norm_num
  set e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ (1 / 2 : ℝ) hh).toMeasurableEquiv with he
  have hmap : Measure.map e volume = ENNReal.ofReal 2 • (volume : Measure ℝ) := by
    have h := Real.map_volume_mul_left hh
    rw [show |(1 / 2 : ℝ)⁻¹| = 2 by norm_num] at h
    exact h
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  have h1 : ((Ioi (0 : ℝ)).indicator fun t => F (t / 2)) = fun t => (Ioi (0 : ℝ)).indicator F (e t) := by
    funext t
    have : e t = t / 2 := by simp [he]; ring
    rw [this]
    by_cases ht : 0 < t
    · simp [ht, half_pos ht]
    · have : ¬ (0 < t / 2) := by intro h; exact ht (by linarith)
      simp [ht, this]
  rw [h1, ← lintegral_map_equiv, hmap, lintegral_smul_measure]
  norm_num

/-- The occupation integral of the standard path is twice ParameterizedWalk's speed-2 occupation integral. -/
theorem occupationIntegral_pathFrom (U : Set (Euc d)) (g : Euc d → ℝ≥0∞) (x : Euc d) (w : BrownianPath d) :
    occupationIntegral U g (GMCTilings.pathFrom x w) = 2 * occupationIntegral U g (startAt x w) := by
  unfold occupationIntegral
  rw [← setLIntegral_Ioi_comp_half]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht' : (0 : ℝ) ≤ t := le_of_lt ht
  have hhalf : (t / 2).toNNReal = t.toNNReal / 2 := by
    rw [Real.toNNReal_div ht']
    simp
  have hpos : GMCTilings.pathFrom x w t.toNNReal = startAt x w (t / 2).toNNReal := by
    rw [hhalf, startAt_apply, GMCTilings.pathFrom_apply, mul_div_cancel₀ _ two_ne_zero]
  have hiff : ((t.toNNReal : ℝ≥0∞) < pathExitTime U (GMCTilings.pathFrom x w)) ↔
      (((t / 2).toNNReal : ℝ≥0) : ℝ≥0∞) < pathExitTime U (startAt x w) := by
    rw [pathExitTime_pathFrom, hhalf, ENNReal.coe_div two_ne_zero, ENNReal.coe_ofNat]
    have key := ENNReal.div_lt_iff (a := pathExitTime U (startAt x w)) (b := 2) (c := (t.toNNReal : ℝ≥0∞))
      (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)
    rw [key, mul_comm]
  simp only [indicator, mem_ofPred_eq, hiff, hpos]

/-- `E_x ∫_0^{τ_U} g(B_s) ds = 2 · E^{PW}_x ∫_0^{τ_U} g(B^{(2)}_s) ds`. -/
theorem lintegral_occupationIntegral_bm (x : Euc d) (U : Set (Euc d)) (g : Euc d → ℝ≥0∞) :
    ∫⁻ ω, occupationIntegral U g ω ∂(bm x) = 2 * brownianLIntegral x (occupationIntegral U g) := by
  rw [bm_eq_map_pathFromEquiv, lintegral_map_equiv]
  simp only [pathFromEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, occupationIntegral_pathFrom]
  rw [lintegral_const_mul' _ _ (by norm_num), brownianLIntegral]

theorem greenBall_of_not_mem {R : ℝ} {x y : Euc d} (h : ¬ (x ∈ ball (0 : Euc d) R ∧ y ∈ ball (0 : Euc d) R)) :
    greenBall d R x y = 0 := by
  classical
  unfold greenBall
  exact ite_eq_right_iff.mpr fun h' => absurd h' h

theorem greenBall_of_mem {R : ℝ} {x y : Euc d} (hx : x ∈ ball (0 : Euc d) R) (hy : y ∈ ball (0 : Euc d) R)
    (hxy : x ≠ y) : greenBall d R x y = ENNReal.ofReal (2 * ballGreen d 0 R x y) := by
  simp [greenBall, hx, hy, hxy, Copy.ballGreen_eq]

/-- **Lemma L2.6 (d)** (occupation formula): for `x ∈ B(0,R)` and Borel `f ≥ 0`,
`E_x ∫_0^{τ_R} f(B_s) ds = ∫ G_R(x,y) f(y) dy`. -/
theorem lintegral_occupation_greenBall (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) {x : Euc d}
    (hx : x ∈ ball (0 : Euc d) R) {f : Euc d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, occupationIntegral (ball (0 : Euc d) R) f ω ∂(bm x) = ∫⁻ y, greenBall d R x y * f y := by
  have hd1 : 1 ≤ d := by omega
  have : Nontrivial (Euc d) := nontrivial_euc hd1
  rw [lintegral_occupationIntegral_bm, (isGreenFunction_ball (q := (0 : Euc d)) hd hR x hx).2 f hf,
    ← lintegral_const_mul' _ _ (by norm_num), ← lintegral_indicator measurableSet_ball]
  refine lintegral_congr_ae ?_
  have hne : ∀ᵐ y ∂(volume : Measure (Euc d)), y ≠ x := by
    rw [ae_iff]
    simp only [ne_eq, not_not, ofPred_eq_eq_singleton]
    exact measure_singleton x
  filter_upwards [hne] with y hy
  by_cases hyB : y ∈ ball (0 : Euc d) R
  · rw [indicator_of_mem hyB, greenBall_of_mem hx hyB (Ne.symm hy), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat, mul_assoc]
  · rw [indicator_of_notMem hyB, greenBall_of_not_mem (fun h => hyB h.2), zero_mul]

/-! ### (a) The reflection identity, symmetry, continuity off the diagonal -/

/-- **Lemma L2.6 (a)**: `ψ_R(x,y) − |x−y|² = (R² − |x|²)(R² − |y|²)/R²`. -/
theorem ballReflectionSq_zero_sub (R : ℝ) (x y : Euc d) :
    ballReflectionSq 0 R x y - ‖x - y‖ ^ 2 = (R ^ 2 - ‖x‖ ^ 2) * (R ^ 2 - ‖y‖ ^ 2) / R ^ 2 := by
  simp [ballReflectionSq]

/-- The blueprint's form `ψ_R(x,y) = |x|²|y|²/R² − 2 x·y + R²` of ParameterizedWalk's `ballReflectionSq 0 R`. -/
theorem ballReflectionSq_zero_eq {R : ℝ} (hR : R ≠ 0) (x y : Euc d) :
    ballReflectionSq 0 R x y = ‖x‖ ^ 2 * ‖y‖ ^ 2 / R ^ 2 - 2 * inner ℝ x y + R ^ 2 := by
  simp only [ballReflectionSq, sub_zero]
  rw [norm_sub_sq_real]
  field_simp
  ring

/-- `G_R` is symmetric (Lemma L2.6 (a)). -/
theorem greenBall_symm (R : ℝ) (x y : Euc d) : greenBall d R x y = greenBall d R y x := by
  by_cases h : x ∈ ball (0 : Euc d) R ∧ y ∈ ball (0 : Euc d) R
  · by_cases hxy : x = y
    · rw [hxy]
    · rw [greenBall_of_mem h.1 h.2 hxy, greenBall_of_mem h.2 h.1 (Ne.symm hxy), ballGreen_symm]
  · rw [greenBall_of_not_mem h, greenBall_of_not_mem (fun h' => h ⟨h'.2, h'.1⟩)]

theorem continuousAt_ballGreen_uncurry (hd : 2 ≤ d) {R : ℝ} {p : Euc d × Euc d} (hp : p.1 ≠ p.2)
    (hψ : 0 < ballReflectionSq 0 R p.1 p.2) :
    ContinuousAt (fun q : Euc d × Euc d => ballGreen d 0 R q.1 q.2) p := by
  simp only [ballGreen_eq]
  have h1 : 0 < ‖p.1 - p.2‖ ^ 2 := by
    have : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hp)
    positivity
  refine ContinuousAt.sub ?_ ?_
  · exact ContinuousAt.comp (g := newtonProfile d) (continuousAt_newtonProfile hd h1) (by fun_prop)
  · refine ContinuousAt.comp (g := newtonProfile d) (continuousAt_newtonProfile hd hψ) ?_
    unfold ballReflectionSq
    fun_prop

theorem ballGreen_zero_of_mem_sphere_right {R : ℝ} {x y : Euc d} (hy : y ∈ sphere (0 : Euc d) R) :
    ballGreen d 0 R x y = 0 := by
  rw [ballGreen_symm]
  exact ballGreen_eq_zero_of_mem_sphere hy x

theorem mem_sphere_of_mem_closedBall_of_not_mem_ball {R : ℝ} {x : Euc d} (h1 : x ∈ closedBall (0 : Euc d) R)
    (h2 : x ∉ ball (0 : Euc d) R) : x ∈ sphere (0 : Euc d) R := by
  rw [mem_closedBall_zero_iff] at h1
  rw [mem_ball_zero_iff, not_lt] at h2
  rw [mem_sphere_zero_iff_norm]
  exact le_antisymm h1 h2

/-- **Lemma L2.6 (a)**: `G_R` is continuous on `{x ≠ y}`. -/
theorem continuousOn_greenBall (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) :
    ContinuousOn (fun p : Euc d × Euc d => greenBall d R p.1 p.2) {p | p.1 ≠ p.2} := by
  have hopen : IsOpen {p : Euc d × Euc d | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
  refine (hopen.continuousOn_iff).mpr fun p hp => ?_
  have hev : ∀ᶠ q in 𝓝 p, q.1 ≠ q.2 := hopen.mem_nhds hp
  by_cases hcl : p.1 ∈ closedBall (0 : Euc d) R ∧ p.2 ∈ closedBall (0 : Euc d) R
  · have hψ : 0 < ballReflectionSq 0 R p.1 p.2 := by
      have : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hp)
      exact lt_of_lt_of_le (by positivity) (norm_sub_sq_le_ballReflectionSq hR hcl.1 hcl.2)
    have hc : ContinuousAt (fun q : Euc d × Euc d => ENNReal.ofReal (2 * ballGreen d 0 R q.1 q.2)) p :=
      ENNReal.continuous_ofReal.continuousAt.comp
        (continuousAt_const.mul (continuousAt_ballGreen_uncurry hd hp hψ))
    by_cases hin : p.1 ∈ ball (0 : Euc d) R ∧ p.2 ∈ ball (0 : Euc d) R
    · have hev2 : ∀ᶠ q in 𝓝 p, q.1 ∈ ball (0 : Euc d) R ∧ q.2 ∈ ball (0 : Euc d) R :=
        ((isOpen_ball.preimage continuous_fst).inter (isOpen_ball.preimage continuous_snd)).mem_nhds hin
      refine hc.congr ?_
      filter_upwards [hev, hev2] with q hq1 hq2
      rw [greenBall_of_mem hq2.1 hq2.2 hq1]
    · have hzero : ballGreen d 0 R p.1 p.2 = 0 := by
        by_cases h1 : p.1 ∈ ball (0 : Euc d) R
        · exact ballGreen_zero_of_mem_sphere_right
            (mem_sphere_of_mem_closedBall_of_not_mem_ball hcl.2 fun h2 => hin ⟨h1, h2⟩)
        · exact ballGreen_eq_zero_of_mem_sphere (mem_sphere_of_mem_closedBall_of_not_mem_ball hcl.1 h1) _
      show Tendsto (fun q : Euc d × Euc d => greenBall d R q.1 q.2) (𝓝 p) (𝓝 (greenBall d R p.1 p.2))
      rw [greenBall_of_not_mem hin]
      have hc' : Tendsto (fun q : Euc d × Euc d => ENNReal.ofReal (2 * ballGreen d 0 R q.1 q.2)) (𝓝 p) (𝓝 0) := by
        simpa [hzero] using hc.tendsto
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc'
        (Eventually.of_forall fun q => zero_le) ?_
      filter_upwards [hev] with q hq
      by_cases hqin : q.1 ∈ ball (0 : Euc d) R ∧ q.2 ∈ ball (0 : Euc d) R
      · rw [greenBall_of_mem hqin.1 hqin.2 hq]
      · rw [greenBall_of_not_mem hqin]
        exact zero_le
  · have hopen2 : IsOpen {q : Euc d × Euc d | ¬ (q.1 ∈ closedBall (0 : Euc d) R ∧ q.2 ∈ closedBall (0 : Euc d) R)} :=
      ((isClosed_closedBall.preimage continuous_fst).inter (isClosed_closedBall.preimage continuous_snd)).isOpen_compl
    have hev3 := hopen2.mem_nhds hcl
    have hz : ∀ q : Euc d × Euc d, ¬ (q.1 ∈ closedBall (0 : Euc d) R ∧ q.2 ∈ closedBall (0 : Euc d) R) →
        greenBall d R q.1 q.2 = 0 := fun q hq =>
      greenBall_of_not_mem fun h => hq ⟨ball_subset_closedBall h.1, ball_subset_closedBall h.2⟩
    refine (continuousAt_const (y := (0 : ℝ≥0∞))).congr ?_
    filter_upwards [hev3] with q hq
    exact (hz q hq).symm

/-! ### (b) The bound `G_R ≤ C φ_d` -/

theorem rpow_two_mul_half {r : ℝ} (hr : 0 ≤ r) (a : ℝ) : (r ^ 2) ^ (a / 2) = r ^ a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr]
  congr 1
  push_cast
  ring

/-- `ψ_R ≤ 5R²` on the ball. -/
theorem ballReflectionSq_le {R : ℝ} {x y : Euc d} (hx : x ∈ ball (0 : Euc d) R) (hy : y ∈ ball (0 : Euc d) R) :
    ballReflectionSq 0 R x y ≤ 5 * R ^ 2 := by
  rw [mem_ball_zero_iff] at hx hy
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg _) hx
  have h1 : ‖x - y‖ ^ 2 ≤ 4 * R ^ 2 := by
    have : ‖x - y‖ ≤ 2 * R := (norm_sub_le x y).trans (by linarith)
    nlinarith [norm_nonneg (x - y)]
  have hx0 : 0 ≤ R ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hy0 : 0 ≤ R ^ 2 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hx1 : R ^ 2 - ‖x‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg x]
  have hy1 : R ^ 2 - ‖y‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg y]
  have h2 : (R ^ 2 - ‖x‖ ^ 2) * (R ^ 2 - ‖y‖ ^ 2) / R ^ 2 ≤ R ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul hx1 hy1 hy0 (by positivity)]
  simp only [ballReflectionSq, sub_zero]
  linarith

/-- **Lemma L2.6 (b)**: `G_R(x,y) ≤ C φ_d(|x−y|)` for `x ≠ y`. -/
theorem exists_greenBall_le (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Euc d, x ≠ y → greenBall d R x y ≤ ENNReal.ofReal (C * greenProfile d ‖x - y‖) := by
  have hσ := unitSphereArea_pos (d := d) (by omega)
  by_cases h2 : d = 2
  · subst h2
    set L : ℝ := max 0 (Real.log (5 * R ^ 2))
    refine ⟨(L + 2) / unitSphereArea 2, by positivity, fun x y hxy => ?_⟩
    by_cases hin : x ∈ ball (0 : Euc 2) R ∧ y ∈ ball (0 : Euc 2) R
    · rw [greenBall_of_mem hin.1 hin.2 hxy]
      refine ENNReal.ofReal_le_ofReal ?_
      have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
      have hψ := ballReflectionSq_pos hR hin.1 hin.2
      rw [ballGreen_eq, newtonProfile_two]
      simp only [greenProfile, ite_true]
      set m : ℝ := max 0 (Real.log (1 / ‖x - y‖))
      have hm0 : 0 ≤ m := le_max_left _ _
      have hL0 : 0 ≤ L := le_max_left _ _
      have hlogψ : Real.log (ballReflectionSq 0 R x y) ≤ L :=
        (Real.log_le_log hψ (ballReflectionSq_le hin.1 hin.2)).trans (le_max_right _ _)
      have hlogr : -Real.log (‖x - y‖ ^ 2) ≤ 2 * m := by
        rw [Real.log_pow, show -((2 : ℕ) * Real.log ‖x - y‖) = 2 * Real.log (1 / ‖x - y‖) by
          rw [one_div, Real.log_inv]; push_cast; ring]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
      have key : 2 * (-Real.log (‖x - y‖ ^ 2) / (2 * unitSphereArea 2) -
          -Real.log (ballReflectionSq 0 R x y) / (2 * unitSphereArea 2)) =
          (-Real.log (‖x - y‖ ^ 2) + Real.log (ballReflectionSq 0 R x y)) / unitSphereArea 2 := by
        field_simp
        ring
      rw [key, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hσ]
      nlinarith
    · rw [greenBall_of_not_mem hin]
      exact zero_le
  · have hd3 : 3 ≤ d := by omega
    refine ⟨2 / (((d : ℝ) - 2) * unitSphereArea d), ?_, fun x y hxy => ?_⟩
    · have : (0 : ℝ) < (d : ℝ) - 2 := by
        have : (3 : ℝ) ≤ d := by exact_mod_cast hd3
        linarith
      positivity
    by_cases hin : x ∈ ball (0 : Euc d) R ∧ y ∈ ball (0 : Euc d) R
    · rw [greenBall_of_mem hin.1 hin.2 hxy]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle := ballGreen_le_fundamentalSolution hd3 hR hin.1 hin.2
      simp only [greenProfile, h2, ite_false]
      unfold fundamentalSolution at hle
      rw [newtonProfile_of_ne_two h2] at hle
      simp only at hle
      rw [rpow_two_mul_half (norm_nonneg _)] at hle
      calc 2 * ballGreen d 0 R x y ≤ 2 * (‖x - y‖ ^ (2 - (d : ℝ)) / (((d : ℝ) - 2) * unitSphereArea d)) := by
            linarith
        _ = 2 / (((d : ℝ) - 2) * unitSphereArea d) * ‖x - y‖ ^ (2 - (d : ℝ)) := by ring
    · rw [greenBall_of_not_mem hin]
      exact zero_le

/-! ### (c) The Lipschitz bound away from the pole -/

/-- `F = newtonProfile d` is Lipschitz on `[δ², ∞)` with constant `δ^{-d}/(2σ_d)`. -/
theorem abs_newtonProfile_sub_le (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) {a b : ℝ} (ha : δ ^ 2 ≤ a) (hb : δ ^ 2 ≤ b) :
    |newtonProfile d a - newtonProfile d b| ≤ (δ ^ d)⁻¹ / (2 * unitSphereArea d) * |a - b| := by
  have hσ := unitSphereArea_pos (d := d) (by omega)
  have hδ2 : 0 < δ ^ 2 := by positivity
  have hderiv : ∀ s ∈ Ici (δ ^ 2), HasDerivWithinAt (newtonProfile d) (newtonProfileDeriv d s) (Ici (δ ^ 2)) s :=
    fun s hs => (hasDerivAt_newtonProfile hd (lt_of_lt_of_le hδ2 hs)).hasDerivWithinAt
  have hbound : ∀ s ∈ Ici (δ ^ 2), ‖newtonProfileDeriv d s‖ ≤ (δ ^ d)⁻¹ / (2 * unitSphereArea d) := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le hδ2 hs
    unfold newtonProfileDeriv
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hs0 _),
      abs_of_pos (by positivity : (0 : ℝ) < 2 * unitSphereArea d)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [← sq_rpow_neg_half hδ.le]
    exact Real.rpow_le_rpow_of_nonpos hδ2 hs (by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith)
  have h := (convex_Ici (δ ^ 2)).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hb ha
  simpa [Real.norm_eq_abs] using h

theorem abs_norm_sub_sq_sub_le {R : ℝ} {x y y' : Euc d} (hx : x ∈ closedBall (0 : Euc d) R)
    (hy : y ∈ closedBall (0 : Euc d) R) (hy' : y' ∈ closedBall (0 : Euc d) R) :
    |‖x - y‖ ^ 2 - ‖x - y'‖ ^ 2| ≤ 4 * R * ‖y - y'‖ := by
  rw [mem_closedBall_zero_iff] at hx hy hy'
  have h1 : |‖x - y‖ - ‖x - y'‖| ≤ ‖y - y'‖ := by
    have := abs_norm_sub_norm_le (x - y) (x - y')
    rw [show x - y - (x - y') = y' - y by abel, norm_sub_rev y' y] at this
    exact this
  have h2 : ‖x - y‖ + ‖x - y'‖ ≤ 4 * R := by
    have := norm_sub_le x y; have := norm_sub_le x y'; linarith
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖x - y‖ + ‖x - y'‖)]
  have hR : 0 ≤ R := le_trans (norm_nonneg _) hx
  exact mul_le_mul h2 h1 (abs_nonneg _) (by positivity)

theorem abs_norm_sq_sub_le {R : ℝ} {y y' : Euc d} (hy : y ∈ closedBall (0 : Euc d) R)
    (hy' : y' ∈ closedBall (0 : Euc d) R) : |‖y‖ ^ 2 - ‖y'‖ ^ 2| ≤ 2 * R * ‖y - y'‖ := by
  have := abs_norm_sub_sq_sub_le (x := 0) (mem_closedBall_self (le_trans (norm_nonneg _)
    (mem_closedBall_zero_iff.mp hy))) hy hy'
  simp only [zero_sub, norm_neg] at this
  have hR : 0 ≤ R := le_trans (norm_nonneg _) (mem_closedBall_zero_iff.mp hy)
  rw [mem_closedBall_zero_iff] at hy hy'
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖y‖ + ‖y'‖)]
  have h1 : |‖y‖ - ‖y'‖| ≤ ‖y - y'‖ := abs_norm_sub_norm_le y y'
  exact mul_le_mul (by linarith) h1 (abs_nonneg _) (by positivity)

theorem abs_ballReflectionSq_sub_le {R : ℝ} (hR : 0 < R) {x y y' : Euc d} (hx : x ∈ closedBall (0 : Euc d) R)
    (hy : y ∈ closedBall (0 : Euc d) R) (hy' : y' ∈ closedBall (0 : Euc d) R) :
    |ballReflectionSq 0 R x y - ballReflectionSq 0 R x y'| ≤ 6 * R * ‖y - y'‖ := by
  have h1 := abs_norm_sub_sq_sub_le hx hy hy'
  have h2 := abs_norm_sq_sub_le hy hy'
  have hx' := mem_closedBall_zero_iff.mp hx
  have hc0 : 0 ≤ (R ^ 2 - ‖x‖ ^ 2) / R ^ 2 := div_nonneg (by nlinarith [norm_nonneg x]) (by positivity)
  have hc1 : (R ^ 2 - ‖x‖ ^ 2) / R ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [norm_nonneg x]
  have heq : ballReflectionSq 0 R x y - ballReflectionSq 0 R x y' =
      (‖x - y‖ ^ 2 - ‖x - y'‖ ^ 2) + (R ^ 2 - ‖x‖ ^ 2) / R ^ 2 * (‖y'‖ ^ 2 - ‖y‖ ^ 2) := by
    simp only [ballReflectionSq, sub_zero]
    field_simp
    ring
  rw [heq]
  calc |(‖x - y‖ ^ 2 - ‖x - y'‖ ^ 2) + (R ^ 2 - ‖x‖ ^ 2) / R ^ 2 * (‖y'‖ ^ 2 - ‖y‖ ^ 2)|
      ≤ |‖x - y‖ ^ 2 - ‖x - y'‖ ^ 2| + |(R ^ 2 - ‖x‖ ^ 2) / R ^ 2 * (‖y'‖ ^ 2 - ‖y‖ ^ 2)| := abs_add_le _ _
    _ ≤ 4 * R * ‖y - y'‖ + 1 * (2 * R * ‖y - y'‖) := by
        refine add_le_add h1 ?_
        rw [abs_mul, abs_of_nonneg hc0, abs_sub_comm]
        exact mul_le_mul hc1 h2 (abs_nonneg _) zero_le_one
    _ = 6 * R * ‖y - y'‖ := by ring

/-- On the closed ball (off the pole), `G_R(x,·) = 2 · ballGreen d 0 R x ·` in real values. -/
theorem greenBall_toReal_of_mem_closedBall (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) {x y : Euc d}
    (hx : x ∈ ball (0 : Euc d) R) (hy : y ∈ closedBall (0 : Euc d) R) (hxy : x ≠ y) :
    (greenBall d R x y).toReal = 2 * ballGreen d 0 R x y := by
  by_cases hyB : y ∈ ball (0 : Euc d) R
  · rw [greenBall_of_mem hx hyB hxy, ENNReal.toReal_ofReal]
    exact mul_nonneg (by norm_num) (ballGreen_nonneg hd hR (ball_subset_closedBall hx) hy hxy)
  · rw [greenBall_of_not_mem (fun h => hyB h.2),
      ballGreen_zero_of_mem_sphere_right (mem_sphere_of_mem_closedBall_of_not_mem_ball hy hyB)]
    simp

/-- A segment from a point of the closed ball to a point outside crosses the sphere. -/
theorem exists_mem_segment_norm_eq {R : ℝ} {y y' : Euc d} (hy : y ∈ closedBall (0 : Euc d) R)
    (hy' : y' ∉ closedBall (0 : Euc d) R) :
    ∃ z ∈ segment ℝ y y', z ∈ closedBall (0 : Euc d) R ∧ ‖z‖ = R ∧ ‖y - z‖ ≤ ‖y - y'‖ := by
  rw [mem_closedBall_zero_iff] at hy
  rw [mem_closedBall_zero_iff, not_le] at hy'
  set f : ℝ → ℝ := fun s => ‖AffineMap.lineMap y y' s‖ with hf
  have hcont : ContinuousOn f (Icc 0 1) := by
    refine Continuous.continuousOn ?_
    simp only [hf, AffineMap.lineMap_apply_module']
    fun_prop
  have hivt := intermediate_value_Icc (zero_le_one' ℝ) hcont
  have hRmem : R ∈ Icc (f 0) (f 1) := by
    simp only [hf, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
    exact ⟨hy, hy'.le⟩
  obtain ⟨s, hs, hfs⟩ := hivt hRmem
  refine ⟨AffineMap.lineMap y y' s, ?_, ?_, hfs, ?_⟩
  · rw [segment_eq_image_lineMap]
    exact ⟨s, hs, rfl⟩
  · rw [mem_closedBall_zero_iff]
    exact hfs.le
  · rw [AffineMap.lineMap_apply_module', show y - (s • (y' - y) + y) = -(s • (y' - y)) by abel, norm_neg,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, norm_sub_rev y y']
    exact mul_le_of_le_one_left (norm_nonneg _) hs.2

/-- **Lemma L2.6 (c)**: if the segment `[y, y']` stays at distance `≥ δ` from `x`, then
`|G_R(x,y) − G_R(x,y')| ≤ L δ^{−d} |y − y'|` (real values; `G_R` is finite off the pole). -/
theorem exists_abs_greenBall_sub_le (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ δ : ℝ, 0 < δ → ∀ x y y' : Euc d, (∀ z ∈ segment ℝ y y', δ ≤ ‖x - z‖) →
      |(greenBall d R x y).toReal - (greenBall d R x y').toReal| ≤ L * (δ ^ d)⁻¹ * ‖y - y'‖ := by
  have hσ := unitSphereArea_pos (d := d) (by omega)
  refine ⟨10 * R / unitSphereArea d, by positivity, fun δ hδ x y y' hseg => ?_⟩
  have hRHS : 0 ≤ 10 * R / unitSphereArea d * (δ ^ d)⁻¹ * ‖y - y'‖ := by positivity
  by_cases hx : x ∈ ball (0 : Euc d) R
  swap
  · rw [greenBall_of_not_mem (fun h => hx h.1), greenBall_of_not_mem (fun h => hx h.1)]
    simpa using hRHS
  -- the estimate between two points of the closed ball
  have key : ∀ z z' : Euc d, z ∈ closedBall (0 : Euc d) R → z' ∈ closedBall (0 : Euc d) R →
      δ ≤ ‖x - z‖ → δ ≤ ‖x - z'‖ →
      |(greenBall d R x z).toReal - (greenBall d R x z').toReal| ≤
        10 * R / unitSphereArea d * (δ ^ d)⁻¹ * ‖z - z'‖ := by
    intro z z' hz hz' hδz hδz'
    have hxz : x ≠ z := fun h => by rw [h, sub_self, norm_zero] at hδz; linarith
    have hxz' : x ≠ z' := fun h => by rw [h, sub_self, norm_zero] at hδz'; linarith
    rw [greenBall_toReal_of_mem_closedBall hd hR hx hz hxz, greenBall_toReal_of_mem_closedBall hd hR hx hz' hxz',
      ballGreen_eq, ballGreen_eq]
    have hxc := ball_subset_closedBall hx
    have hs1 : δ ^ 2 ≤ ‖x - z‖ ^ 2 := pow_le_pow_left₀ hδ.le hδz 2
    have hs2 : δ ^ 2 ≤ ‖x - z'‖ ^ 2 := pow_le_pow_left₀ hδ.le hδz' 2
    have hp1 : δ ^ 2 ≤ ballReflectionSq 0 R x z := hs1.trans (norm_sub_sq_le_ballReflectionSq hR hxc hz)
    have hp2 : δ ^ 2 ≤ ballReflectionSq 0 R x z' := hs2.trans (norm_sub_sq_le_ballReflectionSq hR hxc hz')
    have e1 := abs_newtonProfile_sub_le hd hδ hs1 hs2
    have e2 := abs_newtonProfile_sub_le hd hδ hp1 hp2
    have f1 := abs_norm_sub_sq_sub_le hxc hz hz'
    have f2 := abs_ballReflectionSq_sub_le hR hxc hz hz'
    set K := (δ ^ d)⁻¹ / (2 * unitSphereArea d) with hK
    have hK0 : 0 ≤ K := by positivity
    calc |2 * (newtonProfile d (‖x - z‖ ^ 2) - newtonProfile d (ballReflectionSq 0 R x z)) -
          2 * (newtonProfile d (‖x - z'‖ ^ 2) - newtonProfile d (ballReflectionSq 0 R x z'))|
        = 2 * |(newtonProfile d (‖x - z‖ ^ 2) - newtonProfile d (‖x - z'‖ ^ 2)) -
            (newtonProfile d (ballReflectionSq 0 R x z) - newtonProfile d (ballReflectionSq 0 R x z'))| := by
          rw [← abs_two, ← abs_mul, abs_two]; ring_nf
      _ ≤ 2 * (K * |‖x - z‖ ^ 2 - ‖x - z'‖ ^ 2| +
            K * |ballReflectionSq 0 R x z - ballReflectionSq 0 R x z'|) := by
          gcongr
          exact (abs_sub _ _).trans (add_le_add e1 e2)
      _ ≤ 2 * (K * (4 * R * ‖z - z'‖) + K * (6 * R * ‖z - z'‖)) := by gcongr
      _ = 10 * R / unitSphereArea d * (δ ^ d)⁻¹ * ‖z - z'‖ := by
          rw [hK]; field_simp; ring
  have hδy : δ ≤ ‖x - y‖ := hseg y (left_mem_segment ℝ y y')
  have hδy' : δ ≤ ‖x - y'‖ := hseg y' (right_mem_segment ℝ y y')
  by_cases hy : y ∈ closedBall (0 : Euc d) R <;> by_cases hy' : y' ∈ closedBall (0 : Euc d) R
  · exact key y y' hy hy' hδy hδy'
  · obtain ⟨z, hzs, hz, hzR, hyz⟩ := exists_mem_segment_norm_eq hy hy'
    have hz0 : (greenBall d R x z).toReal = 0 := by
      rw [greenBall_of_not_mem fun h => by have := mem_ball_zero_iff.mp h.2; linarith]
      simp
    have hy'0 : (greenBall d R x y').toReal = 0 := by
      rw [greenBall_of_not_mem fun h => hy' (ball_subset_closedBall h.2)]
      simp
    rw [hy'0, ← hz0]
    exact (key y z hy hz hδy (hseg z hzs)).trans (by gcongr)
  · obtain ⟨z, hzs, hz, hzR, hyz⟩ := exists_mem_segment_norm_eq hy' hy
    have hz0 : (greenBall d R x z).toReal = 0 := by
      rw [greenBall_of_not_mem fun h => by have := mem_ball_zero_iff.mp h.2; linarith]
      simp
    have hy0 : (greenBall d R x y).toReal = 0 := by
      rw [greenBall_of_not_mem fun h => hy (ball_subset_closedBall h.2)]
      simp
    rw [hy0, ← hz0, abs_sub_comm, norm_sub_rev]
    rw [segment_symm] at hzs
    exact (key y' z hy' hz hδy' (hseg z hzs)).trans (by gcongr)
  · rw [greenBall_of_not_mem fun h => hy (ball_subset_closedBall h.2),
      greenBall_of_not_mem fun h => hy' (ball_subset_closedBall h.2)]
    simpa using hRHS

end LBMHigherDim
