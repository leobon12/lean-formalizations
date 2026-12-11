import LBMHigherDim.LBM.JointMeas
import LBMHigherDim.TimeChange.Bundle
import LBMHigherDim.GMC.FirstMoment

/-!
# Tools for the coordinate change (target (a9); Lemma L2.14, Proposition 5.2)

* `isKatoPB_scaleMeasure`: `ν ∈ 𝒦_pb ⇒ c^{2−d} ν(z + c ·) ∈ 𝒦_pb`.
* `clockExists_isoPath_iff`: `Λ` is covariant under rigid motions (GMCTilings' approximations are, exactly).
* `scalePath_eq_isoPath_simPullPath`, `measurable_simPullPath`.
* `invClock_eq_mul_of_scale`: if `F'_s = F_{c² s}` then `C_t = c² C'_t`.
* `measurableSet_tcGoodSet_family`: `Λ*[M x]` is jointly measurable in `(x, b)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

theorem preimage_scale_ball (z y : Euc d) {c : ℝ} (hc : 0 < c) (r : ℝ) :
    (fun x : Euc d => c⁻¹ • (x - z)) ⁻¹' ball y r = ball (z + c • y) (c * r) := by
  ext x
  simp only [Set.mem_preimage, mem_ball, dist_eq_norm]
  have e : c⁻¹ • (x - z) - y = c⁻¹ • (x - (z + c • y)) := by
    rw [smul_sub, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]; abel
  rw [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le), inv_mul_lt_iff₀ hc]

/-- **Scaling preserves `𝒦_pb`.** -/
theorem isKatoPB_scaleMeasure (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsKatoPB ν) (z : Euc d) {c : ℝ}
    (hc : 0 < c) : IsKatoPB (GMCTilings.scaleMeasure z c ν) := by
  obtain ⟨hlf, a, hda, hpow⟩ := hν
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : 0 ≤ a := by linarith
  have hf : Measurable fun x : Euc d => c⁻¹ • (x - z) := by fun_prop
  have hmap : ∀ y r, (ν.map fun x : Euc d => c⁻¹ • (x - z)) (ball y r) = ν (ball (z + c • y) (c * r)) := by
    intro y r
    rw [Measure.map_apply hf measurableSet_ball, preimage_scale_ball z y hc r]
  have hlf' : IsLocallyFiniteMeasure (ν.map fun x : Euc d => c⁻¹ • (x - z)) :=
    ⟨fun y => ⟨ball y 1, ball_mem_nhds y one_pos, by rw [hmap]; exact measure_ball_lt_top⟩⟩
  refine ⟨isLocallyFiniteMeasure_smul_ofReal _ _, a, hda, fun R hR => ?_⟩
  set R' : ℝ := ‖z‖ + c * R + c with hR'
  obtain ⟨C, hC⟩ := hpow R' (by positivity)
  set M : ℝ := (ν (closedBall (0 : Euc d) R')).toReal with hM
  have hMfin : ν (closedBall (0 : Euc d) R') ≠ ⊤ := measure_closedBall_lt_top.ne
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  refine ⟨c ^ (2 - (d : ℝ)) * (max C M * c ^ a), fun y hy r hr => ?_⟩
  set w : Euc d := z + c • y with hw
  have hwR : ‖w‖ ≤ ‖z‖ + c * R := by
    calc ‖w‖ ≤ ‖z‖ + ‖c • y‖ := norm_add_le _ _
      _ = ‖z‖ + c * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hc.le]
      _ ≤ ‖z‖ + c * R := by
          have : ‖y‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hy
          nlinarith
  have hρ0 : 0 < c * r := mul_pos hc hr.1
  have hρc : c * r ≤ c := by nlinarith [hr.2]
  have hρa : 0 ≤ (c * r) ^ a := by positivity
  have hball : ν (ball w (c * r)) ≤ ENNReal.ofReal (max C M * (c * r) ^ a) := by
    rcases le_or_gt (c * r) 1 with h1 | h1
    · have hwm : w ∈ closedBall (0 : Euc d) R' := by
        rw [mem_closedBall, dist_zero_right]; linarith
      calc ν (ball w (c * r)) ≤ ENNReal.ofReal (C * (c * r) ^ a) := hC w hwm (c * r) ⟨hρ0, h1⟩
        _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hρa)
    · have hsub : ball w (c * r) ⊆ closedBall (0 : Euc d) R' := by
        intro v hv
        rw [mem_ball] at hv
        rw [mem_closedBall, dist_zero_right]
        calc ‖v‖ ≤ ‖v - w‖ + ‖w‖ := norm_le_norm_sub_add v w
          _ ≤ c * r + (‖z‖ + c * R) := by rw [← dist_eq_norm]; linarith
          _ ≤ R' := by linarith
      have h1a : 1 ≤ (c * r) ^ a := Real.one_le_rpow h1.le ha
      calc ν (ball w (c * r)) ≤ ν (closedBall (0 : Euc d) R') := measure_mono hsub
        _ = ENNReal.ofReal M := (ENNReal.ofReal_toReal hMfin).symm
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            have : M ≤ max C M := le_max_right _ _
            nlinarith
  unfold GMCTilings.scaleMeasure
  rw [Measure.smul_apply, hmap, smul_eq_mul]
  calc ENNReal.ofReal (c ^ (2 - (d : ℝ))) * ν (ball w (c * r))
      ≤ ENNReal.ofReal (c ^ (2 - (d : ℝ))) * ENNReal.ofReal (max C M * (c * r) ^ a) := by gcongr
    _ = ENNReal.ofReal (c ^ (2 - (d : ℝ)) * (max C M * c ^ a) * r ^ a) := by
        rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hc.le hr.1.le]
        congr 1; ring

/-- `Λ` is covariant under rigid motions: `Λ[ν] ∋ z + Ow ⟺ Λ[ν(z + O ·)] ∋ w`. -/
theorem clockExists_isoPath_iff (z : Euc d) (O : Euc d ≃ₗᵢ[ℝ] Euc d) (ν : Measure (Euc d)) (w : BrownianPath d) :
    GMCTilings.ClockExists ν (PCAF.isoPath z O w) ↔ GMCTilings.ClockExists (PCAF.isoMeasure z O ν) w := by
  unfold GMCTilings.ClockExists
  have e : (fun (k : ℕ) t => GMCTilings.clockApprox ν ((1 / 2) ^ k) (PCAF.isoPath z O w) t) =
      fun k t => GMCTilings.clockApprox (PCAF.isoMeasure z O ν) ((1 / 2) ^ k) w t := by
    funext k t; exact PCAF.clockApprox_isoPath (GMCTilings.dyadic_pos k) z O ν w t
  rw [e]

/-- `c⁻¹(B_{c²·} − z) = U (B'_·)` with `B' = simPullPath c U z B`. -/
theorem scalePath_eq_isoPath_simPullPath (c : ℝ≥0) (U : Euc d ≃ₗᵢ[ℝ] Euc d) (z : Euc d) (b : BrownianPath d) :
    GMCTilings.scalePath z c b = PCAF.isoPath 0 U (simPullPath c U z b) := by
  ext t
  simp only [GMCTilings.scalePath_apply, PCAF.isoPath_apply, simPullPath, ContinuousMap.coe_mk, zero_add,
    map_smul, LinearIsometryEquiv.apply_symm_apply]

theorem measurable_simPullPath (c : ℝ≥0) (U : Euc d ≃ₗᵢ[ℝ] Euc d) (z : Euc d) :
    Measurable (simPullPath c U z) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  simp only [simPullPath, ContinuousMap.coe_mk]
  exact (continuous_const_smul ((c : ℝ)⁻¹)).measurable.comp
    (U.symm.continuous.measurable.comp ((measurable_eval_path (d := d) _).sub measurable_const))

/-- **Inverse clocks under time scaling**: if `F'_s = F_{c² s}` for all `s`, then `C_t = c² C'_t`. -/
theorem invClock_eq_mul_of_scale {A A' : BrownianPath d → ℝ≥0 → ℝ≥0∞} {b b' : BrownianPath d} {c : ℝ≥0}
    (hc : 0 < c) (h : ∀ s, A' b' s = A b (c ^ 2 * s)) (t : ℝ≥0) :
    invClock A b t = (c : ℝ≥0∞) ^ 2 * invClock A' b' t := by
  have hc2 : (c : ℝ≥0∞) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hc.ne')
  have hc2' : (c : ℝ≥0∞) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  unfold invClock
  rw [ENNReal.mul_iInf_of_ne hc2 hc2']
  apply le_antisymm
  · refine le_iInf fun s => ?_
    rw [ENNReal.mul_iInf_of_ne hc2 hc2']
    refine le_iInf fun hs => ?_
    rw [h s] at hs
    refine (iInf₂_le (c ^ 2 * s) hs).trans (le_of_eq ?_)
    push_cast; rfl
  · refine le_iInf₂ fun u hu => ?_
    have hc2r : (c ^ 2 : ℝ≥0) ≠ 0 := pow_ne_zero _ hc.ne'
    have hs : c ^ 2 * (u / c ^ 2) = u := mul_div_cancel₀ u hc2r
    refine (iInf_le _ (u / c ^ 2)).trans ?_
    rw [ENNReal.mul_iInf_of_ne hc2 hc2']
    refine (iInf_le _ (by rw [h, hs]; exact hu)).trans (le_of_eq ?_)
    rw [← hs]; push_cast; rw [hs]

end LBMHigherDim
