import LBMHigherDim.Brownian.BridgeDensity
import LBMHigherDim.Brownian.StrongMarkov
import LBMHigherDim.PCAF.Killed

/-!
# The tail of the exit time of a ball (blueprint L1B, Lemma L1B.9 (b))

* `bm_norm_lt_le_half`: `P_x(|B_{r²}| < r) ≤ θ_d ≤ 1/2` for `d ≥ 2` (`θ_d = 2^{−d/2}/Γ(d/2+1)`: heat kernel bound
  `heat_le` and the volume of the ball);
* `bm_grid_le`: `P_x(|B_{j r²}| < r for 1 ≤ j ≤ k) ≤ 2^{−k}` (Markov property at the fixed time `r²`, by induction);
* `bm_exitBall_gt_le`: `P_x(τ_r > k r²) ≤ 2^{−k}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- The real constant: `(2π r²)^{−d/2} r^d √π^d / Γ(d/2 + 1) ≤ 1/2` for `d ≥ 2`. -/
theorem heat_ball_const_le (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) :
    (2 * Real.pi * r ^ 2) ^ (-(d : ℝ) / 2) * (r ^ d * (Real.sqrt Real.pi ^ d / Real.Gamma (d / 2 + 1))) ≤ 1 / 2 := by
  have hπ := Real.pi_pos
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hΓ : 1 ≤ Real.Gamma (d / 2 + 1) := by
    have h := Real.Gamma_strictMonoOn_Ici.monotoneOn (show (2 : ℝ) ∈ Ici 2 from Set.mem_Ici.2 le_rfl)
      (show (d : ℝ) / 2 + 1 ∈ Ici 2 by simp only [mem_Ici]; linarith) (by linarith)
    rwa [Real.Gamma_two] at h
  have hΓpos : 0 < Real.Gamma (d / 2 + 1) := by linarith
  have e1 : (2 * Real.pi * r ^ 2) ^ (-(d : ℝ) / 2) = (2 : ℝ) ^ (-(d : ℝ) / 2) * Real.pi ^ (-(d : ℝ) / 2) *
      (r ^ d)⁻¹ := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [show r ^ 2 = r ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hr.le, show (2 : ℝ) * (-(d : ℝ) / 2) = -(d : ℝ) by ring,
      Real.rpow_neg hr.le, Real.rpow_natCast]
  have e2 : Real.sqrt Real.pi ^ d = Real.pi ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hπ.le]
    ring_nf
  rw [e1, e2]
  have hr' : r ^ d ≠ 0 := by positivity
  have e3 : (2 : ℝ) ^ (-(d : ℝ) / 2) * Real.pi ^ (-(d : ℝ) / 2) * (r ^ d)⁻¹ *
      (r ^ d * (Real.pi ^ ((d : ℝ) / 2) / Real.Gamma (d / 2 + 1))) =
      (2 : ℝ) ^ (-(d : ℝ) / 2) / Real.Gamma (d / 2 + 1) * (Real.pi ^ (-(d : ℝ) / 2) * Real.pi ^ ((d : ℝ) / 2)) := by
    field_simp
  rw [e3, ← Real.rpow_add hπ, show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring, Real.rpow_zero, mul_one]
  have h2 : (2 : ℝ) ^ (-(d : ℝ) / 2) ≤ 1 / 2 := by
    calc (2 : ℝ) ^ (-(d : ℝ) / 2) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
  calc (2 : ℝ) ^ (-(d : ℝ) / 2) / Real.Gamma (d / 2 + 1) ≤ (2 : ℝ) ^ (-(d : ℝ) / 2) / 1 :=
        div_le_div_of_nonneg_left (by positivity) one_pos hΓ
    _ ≤ 1 / 2 := by rw [div_one]; exact h2

/-- **`P_x(|B_{r²}| < r) ≤ 1/2`** for `d ≥ 2`. -/
theorem bm_norm_lt_le_half (hd : 2 ≤ d) (x : Euc d) {r : ℝ≥0} (hr : 0 < r) :
    bm x {ω | ‖ω (r ^ 2)‖ < r} ≤ 1 / 2 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hr2 : (0 : ℝ≥0) < r ^ 2 := by positivity
  have hS : {ω : BrownianPath d | ‖ω (r ^ 2)‖ < r} = (fun ω : BrownianPath d => ω (r ^ 2)) ⁻¹' ball 0 r := by
    ext ω; simp [mem_ball_zero_iff]
  rw [hS, ← Measure.map_apply (measurable_eval_path _) measurableSet_ball, bm_map_eval_eq x hr2,
    withDensity_apply _ measurableSet_ball]
  have hb : ∀ y, ENNReal.ofReal (heat ((r ^ 2 : ℝ≥0) : ℝ) x y) ≤
      ENNReal.ofReal ((2 * Real.pi * (r : ℝ) ^ 2) ^ (-(d : ℝ) / 2)) := fun y => by
    refine ENNReal.ofReal_le_ofReal ?_
    have := heat_le (d := d) (u := ((r ^ 2 : ℝ≥0) : ℝ)) (by positivity) x y
    simpa using this
  calc ∫⁻ y in ball 0 r, ENNReal.ofReal (heat ((r ^ 2 : ℝ≥0) : ℝ) x y)
      ≤ ∫⁻ y in ball (0 : Euc d) r, ENNReal.ofReal ((2 * Real.pi * (r : ℝ) ^ 2) ^ (-(d : ℝ) / 2)) :=
        lintegral_mono fun y => hb y
    _ = ENNReal.ofReal ((2 * Real.pi * (r : ℝ) ^ 2) ^ (-(d : ℝ) / 2)) * volume (ball (0 : Euc d) r) := by
        rw [setLIntegral_const, mul_comm]
    _ ≤ 1 / 2 := by
        have hd0 : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
        rw [EuclideanSpace.volume_ball, Fintype.card_fin, ← ENNReal.ofReal_pow hr'.le,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        calc ENNReal.ofReal ((2 * Real.pi * (r : ℝ) ^ 2) ^ (-(d : ℝ) / 2) *
              ((r : ℝ) ^ d * (Real.sqrt Real.pi ^ d / Real.Gamma (d / 2 + 1))))
            ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal (heat_ball_const_le hd hr')
          _ = 1 / 2 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp

/-- The grid event `{|B_{j r²}| < r for 1 ≤ j ≤ k}`. -/
def gridEvent (r : ℝ≥0) (k : ℕ) : Set (BrownianPath d) :=
  {ω | ∀ j : ℕ, 1 ≤ j → j ≤ k → ‖ω (j * r ^ 2)‖ < r}

theorem measurableSet_gridEvent (r : ℝ≥0) (k : ℕ) : MeasurableSet (gridEvent (d := d) r k) := by
  have e : gridEvent (d := d) r k = ⋂ j : ℕ, ⋂ (_ : 1 ≤ j), ⋂ (_ : j ≤ k), {ω | ‖ω (j * r ^ 2)‖ < r} := by
    ext ω; simp [gridEvent]
  rw [e]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_lt (continuous_norm.measurable.comp (measurable_eval_path _)) measurable_const

theorem gridEvent_succ_subset (r : ℝ≥0) (k : ℕ) :
    gridEvent (d := d) r (k + 1) ⊆ {ω | ‖ω (r ^ 2)‖ < r} ∩ shiftPath (r ^ 2) ⁻¹' gridEvent r k := by
  intro ω hω
  refine ⟨by simpa using hω 1 le_rfl (by omega), fun j hj1 hjk => ?_⟩
  have h := hω (j + 1) (by omega) (by omega)
  have e : shiftPath (r ^ 2) ω (j * r ^ 2) = ω (((j + 1 : ℕ) : ℝ≥0) * r ^ 2) := by
    show ω (r ^ 2 + j * r ^ 2) = _
    congr 1; push_cast; ring
  rw [e]; exact h

/-- **`P_x(|B_{j r²}| < r for 1 ≤ j ≤ k) ≤ 2^{−k}`** (Markov property at the fixed time `r²`). -/
theorem bm_gridEvent_le (hd : 2 ≤ d) {r : ℝ≥0} (hr : 0 < r) (k : ℕ) :
    ∀ x : Euc d, bm x (gridEvent r k) ≤ (1 / 2) ^ k := by
  induction k with
  | zero => intro x; simpa using prob_le_one (μ := bm x)
  | succ k ih =>
    intro x
    have hτ : IsStoppingTime (pathFiltPlus d) (fun _ : BrownianPath d => ((r ^ 2 : ℝ≥0) : ℝ≥0∞)) :=
      isStoppingTime_const (pathFiltPlus d) (r ^ 2)
    have hS0 : MeasurableSet[pathSigma d (r ^ 2)] {ω : BrownianPath d | ‖ω (r ^ 2)‖ < r} :=
      measurableSet_lt (continuous_norm.measurable.comp (measurable_eval_pathSigma le_rfl)) measurable_const
    have hS : MeasurableSet[hτ.measurableSpace] {ω : BrownianPath d | ‖ω (r ^ 2)‖ < r} := by
      rw [measurableSet_of_pathFiltPlus]
      refine ⟨pathSigma_le d _ _ hS0, fun t => ?_⟩
      by_cases ht : r ^ 2 ≤ t
      · have : {ω : BrownianPath d | ‖ω (r ^ 2)‖ < r} ∩ {ω : BrownianPath d | ((r ^ 2 : ℝ≥0) : ℝ≥0∞) ≤ t} =
            {ω | ‖ω (r ^ 2)‖ < r} := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
          exact ⟨fun h => h.1, fun h => ⟨h, by exact_mod_cast ht⟩⟩
        rw [this]
        exact pathSigmaPlus_mono ht _ (pathSigma_le_pathSigmaPlus d _ _ hS0)
      · have : {ω : BrownianPath d | ‖ω (r ^ 2)‖ < r} ∩ {ω : BrownianPath d | ((r ^ 2 : ℝ≥0) : ℝ≥0∞) ≤ t} = ∅ := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
          exact fun _ h => ht (by exact_mod_cast h)
        rw [this]
        exact @MeasurableSet.empty _ (pathSigmaPlus d t)
    have hF : Measurable ((gridEvent (d := d) r k).indicator (1 : BrownianPath d → ℝ≥0∞)) :=
      measurable_one.indicator (measurableSet_gridEvent r k)
    have h := setLIntegral_bm_strongMarkov x hτ hS hF
    have huniv : {ω : BrownianPath d | ‖ω (r ^ 2)‖ < r} ∩ {ω : BrownianPath d | ((r ^ 2 : ℝ≥0) : ℝ≥0∞) < ⊤} =
        {ω | ‖ω (r ^ 2)‖ < r} := by ext ω; simp
    rw [huniv] at h
    simp only [ENNReal.toNNReal_coe] at h
    have hSm : MeasurableSet {ω : BrownianPath d | ‖ω (r ^ 2)‖ < r} :=
      measurableSet_lt (continuous_norm.measurable.comp (measurable_eval_path _)) measurable_const
    calc bm x (gridEvent r (k + 1))
        ≤ bm x ({ω | ‖ω (r ^ 2)‖ < r} ∩ shiftPath (r ^ 2) ⁻¹' gridEvent r k) := measure_mono (gridEvent_succ_subset r k)
      _ = ∫⁻ ω in {ω : BrownianPath d | ‖ω (r ^ 2)‖ < r},
            (gridEvent r k).indicator 1 (shiftPath (r ^ 2) ω) ∂(bm x) := by
          rw [← lintegral_indicator_one (hSm.inter ((measurableSet_gridEvent r k).preimage
            (GMCTilings.measurable_shiftPath' _))), ← lintegral_indicator hSm]
          refine lintegral_congr fun ω => ?_
          by_cases h1 : ‖ω (r ^ 2)‖ < r <;> by_cases h2 : shiftPath (r ^ 2) ω ∈ gridEvent r k <;>
            simp [h1, h2, Set.indicator]
      _ = ∫⁻ ω in {ω : BrownianPath d | ‖ω (r ^ 2)‖ < r}, ∫⁻ ω', (gridEvent r k).indicator 1 ω'
            ∂(bm (ω (r ^ 2))) ∂(bm x) := h
      _ ≤ ∫⁻ _ω in {ω : BrownianPath d | ‖ω (r ^ 2)‖ < r}, (1 / 2) ^ k ∂(bm x) := by
          refine lintegral_mono fun ω => ?_
          rw [lintegral_indicator_one (measurableSet_gridEvent r k)]
          exact ih _
      _ = (1 / 2) ^ k * bm x {ω : BrownianPath d | ‖ω (r ^ 2)‖ < r} := setLIntegral_const _ _
      _ ≤ (1 / 2) ^ k * (1 / 2) := by gcongr; exact bm_norm_lt_le_half hd x hr
      _ = (1 / 2) ^ (k + 1) := by rw [pow_succ]

/-- **Lemma L1B.9 (b)**: `P_x(τ_r > k r²) ≤ 2^{−k}` for `d ≥ 2`. -/
theorem bm_exitBall_gt_le (hd : 2 ≤ d) {r : ℝ≥0} (hr : 0 < r) (k : ℕ) (x : Euc d) :
    bm x {ω | (((k : ℝ≥0) * r ^ 2 : ℝ≥0) : ℝ≥0∞) < exitBall r ω} ≤ (1 / 2) ^ k := by
  refine (measure_mono fun ω hω => ?_).trans (bm_gridEvent_le hd hr k x)
  intro j hj1 hjk
  have hlt : ((j * r ^ 2 : ℝ≥0) : ℝ≥0∞) < exitBall r ω := by
    refine lt_of_le_of_lt ?_ hω
    exact_mod_cast mul_le_mul_of_nonneg_right (by exact_mod_cast hjk) (by positivity)
  simpa [mem_ball_zero_iff] using PCAF.mem_ball_of_lt_exitBall hlt

end LBMHigherDim
