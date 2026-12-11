import LBMHigherDim.LBM.Approx
import LBMHigherDim.LBM.JointMeas

/-!
# Theorem L2.B, deterministic part: closeness of potentials controls the clocks (Lemma L2.8(b))

`lintegral_iSup_gapTerm_le`: if `g_R[ν']` and `g_R[ν]` are uniformly `η`-close (`η ≤ 1`) and `g_R[ν] ≤ M`, then
`E_x sup_t |F^{ν'}_{t∧τ_R} − F^ν_{t∧τ_R}|² ≤ η (32M + 18)` for `x ∈ B(0,R)` (the estimate inside LBM-PCAF's stability proof).
`clockGap_exitBall_sq_le_of_measurable`: the pathwise bound of `Approx.lean` for Borel densities.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- **Lemma L2.8(b) for two Kato measures with close potentials.** -/
theorem lintegral_iSup_gapTerm_le (hd : 2 ≤ d) {ν ν' : Measure (Euc d)} (hν : IsKatoPB ν) (hν' : IsKatoPB ν')
    {R : ℝ} (hR : 0 < R) {M : ℝ≥0} (hM : ∀ y, greenPot R ν y ≤ M) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hc1 : ∀ y, greenPot R ν' y ≤ greenPot R ν y + ENNReal.ofReal η)
    (hc2 : ∀ y, greenPot R ν y ≤ greenPot R ν' y + ENNReal.ofReal η) {x : Euc d} (hx : x ∈ ball (0 : Euc d) R) :
    ∫⁻ ω, ⨆ t, gapTerm ν ν' R ω t ∂(bm x) ≤ ENNReal.ofReal (η * (32 * M + 18)) := by
  have hMk' : ∀ y, greenPot R ν' y ≤ ((M + η.toNNReal : ℝ≥0) : ℝ≥0∞) := fun y => by
    rw [ENNReal.coe_add]; exact (hc1 y).trans (add_le_add (hM y) le_rfl)
  have hA := PCAF.isEnergyPair_killedF_of_le hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hν' hR hMk' hx
  have hB := PCAF.isEnergyPair_killedF_of_le hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hν hR hM hx
  have hD : ∀ t ω, PCAF.greenKilled ν' R t ω ≤ PCAF.greenKilled ν R t ω + (η.toNNReal : ℝ≥0∞) := fun t ω => by
    unfold PCAF.greenKilled; split_ifs
    · exact hc1 _
    · simp
  have hD' : ∀ t ω, PCAF.greenKilled ν R t ω ≤ PCAF.greenKilled ν' R t ω + (η.toNNReal : ℝ≥0∞) := fun t ω => by
    unfold PCAF.greenKilled; split_ifs
    · exact hc2 _
    · simp
  refine (hA.lintegral_iSup_sq_sub_le hB hD hD').trans ?_
  have hc : ((η.toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal η := rfl
  have hMc : ((M + η.toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (M + η) := by
    rw [ENNReal.coe_add, hc, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_add M.coe_nonneg hη0.le).symm
  rw [hc, hMc, ← ENNReal.ofReal_coe_nnreal (p := M), ← ENNReal.ofReal_add (by positivity) M.coe_nonneg,
    ← ENNReal.ofReal_pow hη0.le, ← ENNReal.ofReal_ofNat 16, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hM0 : (0 : ℝ) ≤ M := M.coe_nonneg
  nlinarith

/-- The time integral of a Borel density along a path, as the real part of its lintegral. -/
theorem intervalIntegral_eq_toReal_lintegral_of_measurable {ϱ : Euc d → ℝ} (hϱ : Measurable ϱ) (hpos : ∀ y, 0 ≤ ϱ y)
    (b : BrownianPath d) (t : ℝ≥0) :
    ∫ s in (0 : ℝ)..(t : ℝ), ϱ (b s.toNNReal) = (∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (ϱ (b s.toNNReal))).toReal := by
  rw [intervalIntegral.integral_of_le t.coe_nonneg]
  exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun s => hpos _)
    (hϱ.comp (b.continuous.comp continuous_real_toNNReal).measurable).aestronglyMeasurable

/-- `clockGap_exitBall_sq_le` for a Borel density. -/
theorem clockGap_exitBall_sq_le_of_measurable {ν ν' : Measure (Euc d)} {ϱ : Euc d → ℝ} (hϱ : Measurable ϱ)
    (hpos : ∀ y, 0 ≤ ϱ y) (R : ℝ) {b : BrownianPath d}
    (hb : ∀ t : ℝ≥0, pcafClock ν' b t = ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (ϱ (b s.toNNReal))) :
    clockGap ϱ (pcafClock ν) (exitBall R b) b ^ 2 ≤ ⨆ t, gapTerm ν ν' R b t := by
  unfold clockGap
  rw [iSup_sq_eq]
  refine iSup_le fun t => ?_
  rw [iSup_sq_eq]
  refine iSup_le fun ht => ?_
  refine le_trans (le_of_eq ?_) (le_iSup _ t)
  unfold gapTerm
  rw [PCAF.stopTimeAt_of_ge ht, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, hb t,
    intervalIntegral_eq_toReal_lintegral_of_measurable hϱ hpos]

end LBMHigherDim
