import LBMHigherDim.GMC.Path.Mollified
import LBMHigherDim.GMC.Path.JointMeas

/-!
# The mollified path clocks: limits (blueprint L1, proof of Prop L1.14 (b))

For a fixed path `b`:
* `tendsto_lintegral_pathMoll`: `∫_{t>0} c(t) ∫ ρ_{2^{-k}}(b_t − y) Ψ(y) dy dt → ∫_{t>0} c(t) Ψ(b_t)` for continuous finite `Ψ` and a
  bounded weight `c` vanishing after a time `T` (dominated convergence; GMCTilings' `tendsto_lintegral_mollTest`);
* **`lintegral_clockMeasure_le`** (Fatou, the per-path first moment as an upper bound): if for a.e. field the integrals of `c`
  against the approximating clocks converge to the integral against the LBM clock, then
  `E ∫ c dF_g ≤ ∫_{t>0} c(t) w_α(b_t) dt`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- A finite continuous function to `ℝ≥0∞` is bounded on closed balls. -/
theorem exists_bound_closedBall {Ψ : Rd d → ℝ≥0∞} (hΨ : Continuous Ψ) (hfin : ∀ y, Ψ y ≠ ⊤) (R : ℝ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ y ∈ closedBall (0 : Rd d) R, Ψ y ≤ B := by
  rcases (closedBall (0 : Rd d) R).eq_empty_or_nonempty with h | h
  · exact ⟨0, ENNReal.zero_ne_top, by simp [h]⟩
  · obtain ⟨y₀, -, hy₀⟩ := (isCompact_closedBall (0 : Rd d) R).exists_isMaxOn h hΨ.continuousOn
    exact ⟨Ψ y₀, hfin y₀, fun y hy => hy₀ hy⟩

/-- The path is bounded up to time `T`. -/
theorem exists_norm_path_le (b : BrownianPath d) (T : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t : ℝ, t ≤ T → ‖b t.toNNReal‖ ≤ R := by
  have hc : Continuous fun t : ℝ => b t.toNNReal := b.continuous.comp continuous_real_toNNReal
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max T 0)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t ht => ?_⟩
  by_cases h0 : 0 ≤ t
  · exact (hC t ⟨h0, ht.trans (le_max_left _ _)⟩).trans (le_max_left _ _)
  · have e : t.toNNReal = (0 : ℝ).toNNReal := by
      rw [Real.toNNReal_of_nonpos (le_of_not_ge h0), Real.toNNReal_zero]
    rw [e]
    exact (hC 0 ⟨le_rfl, le_max_right _ _⟩).trans (le_max_left _ _)

theorem pathMoll_eq {ε : ℝ} (hε : 0 < ε) (b : BrownianPath d) (y : Rd d) (t : ℝ) :
    pathMoll ε b y t = ENNReal.ofReal (GMCTilings.mollTest ε (b t.toNNReal) y) := by
  rw [pathMoll, GMCTilings.mollTest_comm hε]

/-- **The mollified densities along the path converge** (dominated convergence in time). -/
theorem tendsto_lintegral_pathMoll (b : BrownianPath d) {Ψ : Rd d → ℝ≥0∞} (hΨ : Continuous Ψ) (hfin : ∀ y, Ψ y ≠ ⊤)
    {c : ℝ → ℝ≥0∞} (hc : Measurable c) {C : ℝ≥0∞} (hC : C ≠ ⊤) (hcC : ∀ t, c t ≤ C) {T : ℝ}
    (hcT : ∀ t, T < t → c t = 0) :
    Tendsto (fun k : ℕ => ∫⁻ t in Ioi (0 : ℝ), c t * ∫⁻ y, pathMoll ((1 / 2) ^ k) b y t * Ψ y) atTop
      (𝓝 (∫⁻ t in Ioi (0 : ℝ), c t * Ψ (b t.toNNReal))) := by
  obtain ⟨R, -, hR⟩ := exists_norm_path_le b T
  obtain ⟨B, hB, hBΨ⟩ := exists_bound_closedBall hΨ hfin (R + 1)
  have hεpos : ∀ k : ℕ, (0 : ℝ) < (1 / 2) ^ k := fun k => by positivity
  have hεle : ∀ k : ℕ, ((1 : ℝ) / 2) ^ k ≤ 1 := fun k => pow_le_one₀ (by norm_num) (by norm_num)
  have hinner : ∀ (k : ℕ) (t : ℝ), t ≤ T → ∫⁻ y, pathMoll ((1 / 2) ^ k) b y t * Ψ y ≤ B := by
    intro k t ht
    simp_rw [pathMoll_eq (hεpos k)]
    refine GMCTilings.Rerooting.lintegral_mollTest_le (hεpos k) fun y hy => hBΨ y ?_
    rw [mem_closedBall, dist_zero_right]
    calc ‖y‖ ≤ ‖y - b t.toNNReal‖ + ‖b t.toNNReal‖ := norm_le_norm_sub_add y _
      _ ≤ 1 + R := add_le_add (hy.le.trans (hεle k)) (hR t ht)
      _ = R + 1 := add_comm _ _
  refine tendsto_lintegral_of_dominated_convergence ((Iic T).indicator fun _ => C * B) (fun k => ?_)
    (fun k => ae_of_all _ fun t => ?_) ?_ (ae_of_all _ fun t => ?_)
  · have hj : Measurable fun q : Rd d × ℝ => pathMoll ((1 / 2) ^ k) b q.1 q.2 * Ψ q.1 :=
      (measurable_pathMoll (hεpos k) b).mul (hΨ.measurable.comp measurable_fst)
    exact hc.mul hj.lintegral_prod_left'
  · by_cases ht : t ≤ T
    · rw [indicator_of_mem (show t ∈ Iic T from ht)]
      exact mul_le_mul' (hcC t) (hinner k t ht)
    · show c t * _ ≤ _
      rw [hcT t (not_le.1 ht), zero_mul]
      exact zero_le
  · rw [lintegral_indicator_const measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top hC hB) (ne_top_of_le_ne_top measure_Icc_lt_top.ne
      (measure_mono (fun s hs => ⟨le_of_lt hs.2, hs.1⟩ : Iic T ∩ Ioi 0 ⊆ Icc 0 T)))
  · refine ENNReal.Tendsto.const_mul ?_ (Or.inr (ne_top_of_le_ne_top hC (hcC t)))
    simp_rw [pathMoll_eq (hεpos _)]
    exact (GMCTilings.Rerooting.tendsto_lintegral_mollTest hΨ.continuousAt).comp
      (tendsto_pow_atTop_nhdsWithin_zero_of_lt_one (by norm_num) (by norm_num))

end LBMHigherDim
