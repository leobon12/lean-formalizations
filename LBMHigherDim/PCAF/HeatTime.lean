import LBMHigherDim.PCAF.ClockMeasure
import GMCTilings.Clock.Green

/-!
# Time integrals of the heat kernel (blueprint L2, Lemma L2.12, Step 1; Theorem L2.10(d))

`heatTime a b x y = ∫_{(a,b]} p_t(x,y) dt` (`a ≥ 0`).
* `heatTime_le`: `heatTime a b x y ≤ C |x − y|^{−α}` for every `α ∈ (d−2, d)`-type exponent `α > d − 2` (with `C` depending on
  `b, α, d`): the heat kernel bound `e^{−u} ≤ (u/β)^{−β}`, `β = α/2`, and integrability of `t^{β−d/2}` near `0`;
* `continuousAt_heatTime`: `y ↦ heatTime a b x y` is continuous off `y = x` (dominated convergence).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim.PCAF

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ}

/-- `∫_{(a,b]} p_t(x,y) dt`. -/
noncomputable def heatTime (a b : ℝ) (x y : Euc d) : ℝ≥0∞ := ∫⁻ t in Ioc a b, ENNReal.ofReal (heat t x y)

theorem heat_eq (t : ℝ) (x y : Euc d) :
    heat t x y = (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (2 * t)) := rfl

theorem heat_nonneg {t : ℝ} (ht : 0 ≤ t) (x y : Euc d) : 0 ≤ heat t x y := by
  rw [heat_eq]; positivity

theorem measurable_heat_uncurry (x : Euc d) : Measurable fun p : ℝ × Euc d => heat p.1 x p.2 := by
  simp_rw [heat_eq]; fun_prop

/-- The pointwise bound `p_t(x,y) ≤ c₀ t^{α/2 − d/2} |x−y|^{−α}` (`t > 0`, `x ≠ y`, `α > 0`). -/
theorem heat_le_rpow {α : ℝ} (hα : 0 < α) {t : ℝ} (ht : 0 < t) {x y : Euc d} (hxy : x ≠ y) :
    heat t x y ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) * (2 * (α / 2)) ^ (α / 2) * t ^ (α / 2 - d / 2) *
      ‖x - y‖ ^ (-α) := by
  have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hβ : 0 < α / 2 := by positivity
  have hu : 0 < ‖x - y‖ ^ 2 / (2 * t) := by positivity
  have he := exp_neg_le_rpow hu hβ
  rw [heat_eq, show -‖x - y‖ ^ 2 / (2 * t) = -(‖x - y‖ ^ 2 / (2 * t)) by ring]
  have hpow : (‖x - y‖ ^ 2 / (2 * t) / (α / 2)) ^ (-(α / 2)) =
      (2 * (α / 2)) ^ (α / 2) * t ^ (α / 2) * ‖x - y‖ ^ (-α) := by
    have h1 : ‖x - y‖ ^ 2 / (2 * t) / (α / 2) = ‖x - y‖ ^ 2 * (2 * (α / 2) * t)⁻¹ := by field_simp
    have hb : 0 < 2 * (α / 2) * t := by positivity
    rw [h1, Real.mul_rpow (by positivity) (inv_nonneg.mpr hb.le), Real.inv_rpow hb.le, Real.rpow_neg hb.le, inv_inv,
      Real.mul_rpow (by positivity) ht.le, ← Real.rpow_natCast ‖x - y‖ 2, ← Real.rpow_mul hr.le]
    rw [show ((2 : ℕ) : ℝ) * -(α / 2) = -α by push_cast; ring]
    ring
  have h2 : (2 * Real.pi * t) ^ (-(d : ℝ) / 2) = (2 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) :=
    Real.mul_rpow (by positivity) ht.le
  rw [h2]
  calc (2 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) * Real.exp (-(‖x - y‖ ^ 2 / (2 * t)))
      ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) * ((2 * (α / 2)) ^ (α / 2) * t ^ (α / 2) * ‖x - y‖ ^ (-α)) := by
        rw [← hpow]; gcongr
    _ = _ := by
        rw [show α / 2 - (d : ℝ) / 2 = α / 2 + (-(d : ℝ) / 2) by ring, Real.rpow_add ht]
        ring

/-- **Bound on the heat time integral**: for `α > d − 2`, `∫_{(a,b]} p_t(x,y) dt ≤ C |x−y|^{−α}`. -/
theorem exists_heatTime_le {α : ℝ} (hα : (d : ℝ) - 2 < α) (hα0 : 0 < α) (b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, 0 ≤ a → ∀ x y : Euc d, x ≠ y → heatTime a b x y ≤ ENNReal.ofReal (C * ‖x - y‖ ^ (-α)) := by
  set e : ℝ := α / 2 - d / 2 with he
  have he1 : -1 < e := by rw [he]; linarith
  set c₀ : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * (2 * (α / 2)) ^ (α / 2) with hc₀
  have hint : IntegrableOn (fun t : ℝ => t ^ e) (Ioc 0 (max b 0)) := by
    have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := max b 0) he1
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_max_right b 0)).mp this
  set I : ℝ := ∫ t in Ioc 0 (max b 0), t ^ e with hI
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ioc fun t ht => Real.rpow_nonneg ht.1.le _
  refine ⟨c₀ * I, by positivity, fun a ha x y hxy => ?_⟩
  have hsub : Ioc a b ⊆ Ioc 0 (max b 0) := fun t ht => ⟨ha.trans_lt ht.1, ht.2.trans (le_max_left _ _)⟩
  unfold heatTime
  calc ∫⁻ t in Ioc a b, ENNReal.ofReal (heat t x y)
      ≤ ∫⁻ t in Ioc 0 (max b 0), ENNReal.ofReal (c₀ * ‖x - y‖ ^ (-α) * t ^ e) := by
        refine (lintegral_mono_set hsub).trans' (setLIntegral_mono' measurableSet_Ioc fun t ht => ?_)
        refine ENNReal.ofReal_le_ofReal ((heat_le_rpow hα0 (ha.trans_lt ht.1) hxy).trans (le_of_eq ?_))
        rw [hc₀, he]; ring
    _ = ENNReal.ofReal (c₀ * ‖x - y‖ ^ (-α) * I) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => by
            have := Real.rpow_nonneg ht.1.le e; positivity), integral_const_mul]
    _ = ENNReal.ofReal (c₀ * I * ‖x - y‖ ^ (-α)) := by ring_nf

/-- **Continuity off the diagonal**: `y ↦ ∫_{(a,b]} p_t(x,y) dt` is continuous at `y₀ ≠ x` (`0 ≤ a`, `d ≥ 1`). -/
theorem continuousAt_heatTime (hd : 1 ≤ d) {a b : ℝ} (ha : 0 ≤ a) {x y₀ : Euc d} (hxy : x ≠ y₀) :
    ContinuousAt (heatTime a b x) y₀ := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set ρ : ℝ := ‖x - y₀‖ / 2 with hρ
  have hρ0 : 0 < ρ := by have := norm_pos_iff.mpr (sub_ne_zero.mpr hxy); positivity
  set c₀ : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * (2 * ((d : ℝ) / 2)) ^ ((d : ℝ) / 2) with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  unfold ContinuousAt heatTime
  refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => ENNReal.ofReal (c₀ * ρ ^ (-(d : ℝ))))
    ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun y => ((measurable_heat_uncurry x).comp
      (measurable_id.prodMk measurable_const)).ennreal_ofReal
  · filter_upwards [ball_mem_nhds y₀ hρ0] with y hy
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ENNReal.ofReal_le_ofReal ?_
    have hy' : ρ ≤ ‖x - y‖ := by
      rw [mem_ball, dist_eq_norm] at hy
      have : ‖x - y₀‖ ≤ ‖x - y‖ + ‖y - y₀‖ := by
        calc ‖x - y₀‖ = ‖(x - y) + (y - y₀)‖ := by abel_nf
          _ ≤ _ := norm_add_le _ _
      rw [hρ]; linarith
    have hxy' : x ≠ y := fun h => by rw [h, sub_self, norm_zero] at hy'; linarith
    have := heat_le_rpow (d := d) (α := d) hd0 (ha.trans_lt ht.1) hxy'
    rw [sub_self, Real.rpow_zero, mul_one] at this
    refine this.trans ?_
    rw [← hc₀]
    have hneg : -(d : ℝ) ≤ 0 := by linarith
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hρ0 hy' hneg) hc₀0
  · rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  · refine Eventually.of_forall fun t => ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have : Continuous fun y : Euc d => heat t x y := by simp_rw [heat_eq]; fun_prop
    exact this.continuousAt

end LBMHigherDim.PCAF
