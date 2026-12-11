import LBMHigherDim.Prototype.Brownian

/-!
# Block SPEC, part 2: Riesz-type integrals from a ball bound (blueprint L3, Lemma B.3)

`SpecEst.lintegral_ball_rpow_neg_le`: if `ν(B(z,s)) ≤ K s^b` for `s ∈ (0,ρ]` with `b > ϑ > 0`, then
`∫_{B(z,ρ)} |y−z|^{−ϑ} ν(dy) ≤ K (1 + ϑ/(b−ϑ)) ρ^{b−ϑ}` (in `[0,∞]`; the integrand is `∞` at `y = z`, which is `ν`-null).
Proof by the layer-cake formula (Mathlib `lintegral_eq_lintegral_meas_lt`) instead of the blueprint's dyadic shells.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim.SpecEst

open BouRabeeGwynne

variable {d : ℕ}

/-- A ball bound with a positive exponent excludes an atom at the centre. -/
theorem measure_singleton_eq_zero_of_ball {ν : Measure (Euc d)} {z : Euc d} {ρ b K : ℝ} (hρ : 0 < ρ) (hb : 0 < b)
    (hball : ∀ s ∈ Ioc 0 ρ, ν (ball z s) ≤ ENNReal.ofReal (K * s ^ b)) : ν {z} = 0 := by
  have ht : Tendsto (fun s : ℝ => ENNReal.ofReal (K * s ^ b)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun s : ℝ => K * s ^ b) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const 0 b (Or.inr hb.le))
    have := (ENNReal.continuous_ofReal.tendsto _).comp
      (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    simp only [Real.zero_rpow hb.ne', mul_zero, ENNReal.ofReal_zero] at this
    exact this
  refine le_antisymm (ge_of_tendsto ht ?_) bot_le
  filter_upwards [Ioo_mem_nhdsGT hρ] with s hs
  exact (measure_mono (singleton_subset_iff.mpr (mem_ball_self hs.1))).trans (hball s ⟨hs.1, hs.2.le⟩)

/-- **Riesz integral from a ball bound** (layer cake): if `ν(B(z,s)) ≤ K s^b` for `s ∈ (0,ρ]`, `0 < ϑ < b`, `K ≥ 0`, then
`∫_{B(z,ρ)} |y−z|^{−ϑ} ν(dy) ≤ K (1 + ϑ/(b−ϑ)) ρ^{b−ϑ}`. -/
theorem lintegral_ball_rpow_neg_le {ν : Measure (Euc d)} {z : Euc d} {ρ ϑ b K : ℝ} (hρ : 0 < ρ) (hϑ : 0 < ϑ)
    (hb : ϑ < b) (hK : 0 ≤ K) (hball : ∀ s ∈ Ioc 0 ρ, ν (ball z s) ≤ ENNReal.ofReal (K * s ^ b)) :
    ∫⁻ y in ball z ρ, ENNReal.ofReal ‖y - z‖ ^ (-ϑ) ∂ν ≤ ENNReal.ofReal (K * (1 + ϑ / (b - ϑ)) * ρ ^ (b - ϑ)) := by
  have hb0 : 0 < b := hϑ.trans hb
  have hz : ν {z} = 0 := measure_singleton_eq_zero_of_ball hρ hb0 hball
  set f : Euc d → ℝ := fun y => ‖y - z‖ ^ (-ϑ) with hf
  have hfm : Measurable f := (measurable_id.sub measurable_const).norm.pow_const _
  -- off the centre the integrand is `ofReal ∘ f`
  have hae : ∀ᵐ y ∂(ν.restrict (ball z ρ)), ENNReal.ofReal ‖y - z‖ ^ (-ϑ) = ENNReal.ofReal (f y) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with y hy
    have hyz : 0 < ‖y - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
    exact ENNReal.ofReal_rpow_of_pos hyz
  rw [lintegral_congr_ae hae, lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall fun y => by positivity)
    hfm.aemeasurable]
  set c : ℝ := ρ ^ (-ϑ) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos hρ _
  -- the level sets
  have hlev : ∀ t ∈ Ioi (0 : ℝ), (ν.restrict (ball z ρ)) {y | t < f y} ≤
      (Ioc 0 c).indicator (fun _ => ENNReal.ofReal (K * ρ ^ b)) t +
        (Ioi c).indicator (fun t => ENNReal.ofReal (K * t ^ (-(b / ϑ)))) t := by
    intro t ht
    have ht0 : 0 < t := ht
    rw [Measure.restrict_apply (measurableSet_lt measurable_const hfm)]
    set m : ℝ := min ρ (t ^ (-(1 / ϑ))) with hm
    have hm0 : 0 < m := lt_min hρ (Real.rpow_pos_of_pos ht0 _)
    have hsub : {y | t < f y} ∩ ball z ρ ⊆ ball z m := by
      intro y ⟨hy1, hy2⟩
      have hyz : y ≠ z := by
        rintro rfl
        simp only [hf, mem_ofPred_eq, sub_self, norm_zero, Real.zero_rpow (neg_ne_zero.mpr hϑ.ne')] at hy1
        exact absurd hy1 (not_lt.mpr ht0.le)
      have hw : 0 < ‖y - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyz)
      refine mem_ball.mpr (lt_min (mem_ball.mp hy2) ?_)
      have h1 := Real.rpow_lt_rpow_of_neg ht0 hy1 (show -(1 / ϑ) < 0 by
        simp only [neg_lt_zero, one_div, inv_pos]; exact hϑ)
      rwa [hf, ← Real.rpow_mul hw.le, show -ϑ * -(1 / ϑ) = 1 by field_simp, Real.rpow_one] at h1
    have hmeas : ν ({y | t < f y} ∩ ball z ρ) ≤ ENNReal.ofReal (K * m ^ b) :=
      (measure_mono hsub).trans (hball m ⟨hm0, min_le_left _ _⟩)
    refine hmeas.trans ?_
    rcases le_or_gt t c with htc | htc
    · rw [indicator_of_mem (show t ∈ Ioc 0 c from ⟨ht0, htc⟩), indicator_of_notMem (show t ∉ Ioi c from not_lt.mpr htc),
        add_zero]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm0.le (min_le_left _ _) hb0.le) hK)
    · rw [indicator_of_notMem (show t ∉ Ioc 0 c from fun h => absurd h.2 (not_le.mpr htc)),
        indicator_of_mem (show t ∈ Ioi c from htc), zero_add]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hK)
      calc m ^ b ≤ (t ^ (-(1 / ϑ))) ^ b := Real.rpow_le_rpow hm0.le (min_le_right _ _) hb0.le
        _ = t ^ (-(b / ϑ)) := by rw [← Real.rpow_mul ht0.le]; congr 1; ring
  have hbϑ : -(b / ϑ) < -1 := by
    have : 1 < b / ϑ := (one_lt_div hϑ).mpr hb
    linarith
  have hint : IntegrableOn (fun t : ℝ => K * t ^ (-(b / ϑ))) (Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt hbϑ hc0).const_mul K
  have hI : ∫⁻ t in Ioi c, ENNReal.ofReal (K * t ^ (-(b / ϑ))) =
      ENNReal.ofReal (K * (-c ^ (-(b / ϑ) + 1) / (-(b / ϑ) + 1))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      mul_nonneg hK (Real.rpow_nonneg (hc0.le.trans (le_of_lt ht)) _)), integral_const_mul,
      integral_Ioi_rpow_of_lt hbϑ hc0]
  have hgm : Measurable fun t : ℝ => ENNReal.ofReal (K * t ^ (-(b / ϑ))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const _))
  calc ∫⁻ t in Ioi 0, (ν.restrict (ball z ρ)) {y | t < f y}
      ≤ ∫⁻ t in Ioi 0, ((Ioc 0 c).indicator (fun _ => ENNReal.ofReal (K * ρ ^ b)) t +
          (Ioi c).indicator (fun t => ENNReal.ofReal (K * t ^ (-(b / ϑ)))) t) :=
        setLIntegral_mono' measurableSet_Ioi hlev
    _ = ENNReal.ofReal (K * ρ ^ b) * ENNReal.ofReal c + ∫⁻ t in Ioi c, ENNReal.ofReal (K * t ^ (-(b / ϑ))) := by
        rw [lintegral_add_left (measurable_const.indicator measurableSet_Ioc), lintegral_indicator_const measurableSet_Ioc,
          Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioi, max_self, Real.volume_Ioc, sub_zero,
          lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
          Ioi_inter_Ioi, max_eq_left hc0.le]
    _ = ENNReal.ofReal (K * (1 + ϑ / (b - ϑ)) * ρ ^ (b - ϑ)) := by
        rw [hI, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)]
        · congr 1
          have e1 : ρ ^ b * c = ρ ^ (b - ϑ) := by rw [hc, ← Real.rpow_add hρ]; ring_nf
          have e2 : c ^ (-(b / ϑ) + 1) = ρ ^ (b - ϑ) := by
            rw [hc, ← Real.rpow_mul hρ.le]; congr 1; field_simp; ring
          have hne : -(b / ϑ) + 1 ≠ 0 := by linarith
          have e3 : -ρ ^ (b - ϑ) / (-(b / ϑ) + 1) = ϑ / (b - ϑ) * ρ ^ (b - ϑ) := by
            have hbϑ' : b - ϑ ≠ 0 := by linarith
            rw [div_eq_iff hne]
            field_simp
            ring
          rw [mul_assoc K (ρ ^ b), e1, e2, e3]
          ring
        · have : 0 ≤ -c ^ (-(b / ϑ) + 1) / (-(b / ϑ) + 1) := by
            apply div_nonneg_of_nonpos
            · have := Real.rpow_nonneg hc0.le (-(b / ϑ) + 1); linarith
            · linarith
          positivity

end LBMHigherDim.SpecEst
