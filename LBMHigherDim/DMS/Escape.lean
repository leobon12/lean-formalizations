import LBMHigherDim.DMS.LastExit
import LQGMetric.Field.KilledHeatRefl

/-!
# The escape probability (block DMS)

Blueprint L5B, Lemma L5B.6: for `κ, ε > 0`, `P(ε + B_t + κt > 0 for all t) = 1 − e^{−2κε} > 0`. The hitting probability
`P(∃ t, B_t + κt = −ε) = e^{−2κε}` is LQGMetric's `prob_hit_neg_eq` (Field/KilledHeatRefl.lean:59), applied to the
canonical real Wiener path (recentred so that it vanishes at `0` for every path, `GoodBM`).

* `realWiener_hit`: `W(∃ t, w_t + κt = −ε) = e^{−2κε}`;
* `driftBMLaw_posPaths_pos`: `0 < ℙ^κ_ε(𝒰⁺)` ((F1), first conjunct);
* `map_drPath_belowPaths_ne_zero`: `P(B_v − κv < ε ∀ v) ≠ 0` (the `p_ε > 0` of Lemma L5B.7).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim
namespace DMS

open BouRabeeGwynne

/-- The canonical real path, recentred at `0`, is a `GoodBM` (QuantumZipper's every-path Brownian motion). -/
theorem goodBM_realWiener :
    QuantumZipper.Williams.GoodBM (fun (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) => w t - w 0) realWienerLaw where
  pre := isBrownianReal_realWienerLaw.toIsPreBrownianReal.congr fun t => by
    filter_upwards [ae_realWiener_zero] with w hw
    simp [hw]
  meas t := (ContinuousMap.measurable_eval t).sub (ContinuousMap.measurable_eval 0)
  cont w := w.continuous.sub continuous_const
  zero w := sub_self _

variable {κ ε : ℝ}

/-- `W(∃ t, w_t + κt = −ε) = e^{−2κε}` (blueprint L5B, Lemma L5B.6, the value `1 − p_ε`). -/
theorem realWiener_hit (hκ : 0 < κ) (hε : 0 < ε) :
    realWienerLaw {w | ∃ t : ℝ≥0, w t + κ * t = -ε} = ENNReal.ofReal (Real.exp (-(2 * κ * ε))) := by
  have h := LQGMetric.KilledHeat.prob_hit_neg_eq goodBM_realWiener one_pos hκ (y := -ε) (by linarith)
  have hae : {w : C(ℝ≥0, ℝ) | ∃ t, QuantumZipper.Williams.dpath 1 κ (fun t w => w t - w 0) w t = -ε} =ᵐ[realWienerLaw]
      {w | ∃ t : ℝ≥0, w t + κ * t = -ε} := by
    filter_upwards [ae_realWiener_zero] with w hw
    simp [QuantumZipper.Williams.dpath, hw]
  rw [measureReal_def, measure_congr hae] at h
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), h]
  congr 1
  rw [show 2 * κ * -ε / 1 ^ 2 = -(2 * κ * ε) by ring]

/-- Intermediate values: a path with `w_0 = 0` along which `ε + w_t + κt ≤ 0` somewhere hits `−ε` exactly. -/
theorem exists_hit_of_le {w : C(ℝ≥0, ℝ)} (hw : w 0 = 0) (hε : 0 < ε) {t : ℝ≥0} (ht : ε + w t + κ * t ≤ 0) :
    ∃ s : ℝ≥0, w s + κ * s = -ε := by
  set f : ℝ≥0 → ℝ := fun s => ε + w s + κ * s
  have hf : Continuous f := by fun_prop
  have h0 : f 0 = ε := by simp [f, hw]
  have hmem : (0 : ℝ) ∈ Icc (f t) (f 0) := ⟨ht, by rw [h0]; exact hε.le⟩
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc' (zero_le (a := t)) hf.continuousOn hmem
  exact ⟨s, by simp only [f] at hs; linarith⟩

theorem measurableSet_driftPath_posPaths (κ ε : ℝ) : MeasurableSet (driftPath κ ε ⁻¹' posPaths) :=
  measurable_driftPath κ ε measurableSet_posPaths

/-- **Lemma L5B.6** (blueprint L5B): `ℙ^κ_ε(𝒰⁺) > 0`. -/
theorem driftBMLaw_posPaths_pos (hκ : 0 < κ) (hε : 0 < ε) : 0 < driftBMLaw κ ε posPaths := by
  rw [driftBMLaw, Measure.map_apply (measurable_driftPath κ ε) measurableSet_posPaths]
  refine pos_iff_ne_zero.2 fun h0 => ?_
  have hc : realWienerLaw (driftPath κ ε ⁻¹' posPaths)ᶜ = 1 := by
    rw [prob_compl_eq_one_sub (measurableSet_driftPath_posPaths κ ε), h0, tsub_zero]
  have hsub : (driftPath κ ε ⁻¹' posPaths)ᶜ ≤ᵐ[realWienerLaw] {w | ∃ t : ℝ≥0, w t + κ * t = -ε} := by
    filter_upwards [ae_realWiener_zero] with w hw hmem
    simp only [mem_compl_iff, mem_preimage, posPaths, mem_ofPred_eq, not_forall, not_lt] at hmem
    obtain ⟨t, ht⟩ := hmem
    exact exists_hit_of_le hw hε (by simpa [driftPath] using ht)
  have hle := measure_mono_ae hsub
  rw [hc, realWiener_hit hκ hε] at hle
  have hlt : Real.exp (-(2 * κ * ε)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have : ENNReal.ofReal (Real.exp (-(2 * κ * ε))) < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hlt
  exact absurd hle (not_le.2 this)

/-- `p_ε = P(B_v − κv < ε for all v) ≠ 0` (blueprint L5B, Lemma L5B.6; used in Lemma L5B.7). -/
theorem map_drPath_belowPaths_ne_zero (hκ : 0 < κ) (hε : 0 < ε) :
    realWienerLaw.map (drPath κ) (belowPaths ε) ≠ 0 := by
  rw [Measure.map_apply (measurable_drPath κ) (measurableSet_belowPaths ε)]
  conv_lhs => rw [← map_negPath_realWienerLaw]
  rw [Measure.map_apply measurable_negPath (measurable_drPath κ (measurableSet_belowPaths ε))]
  have e : negPath ⁻¹' (drPath κ ⁻¹' belowPaths ε) = driftPath κ ε ⁻¹' posPaths := by
    ext w
    simp only [mem_preimage, belowPaths, posPaths, mem_ofPred_eq, drPath_apply, negPath_apply, driftPath,
      ContinuousMap.coe_mk]
    exact forall_congr' fun v => by constructor <;> intro h <;> linarith
  rw [e]
  have h := driftBMLaw_posPaths_pos hκ hε
  rw [driftBMLaw, Measure.map_apply (measurable_driftPath κ ε) measurableSet_posPaths] at h
  exact h.ne'

end DMS
end LBMHigherDim
