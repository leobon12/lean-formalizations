import ChargeContinuity.CanHiChaosPos
import NonposCharge.Proofs.S02IndScale

/-!
# The scale rule of the chaos (paper, page 7: "Higher starting depths")

* `exists_zoom`: for `z ∈ ℝ^d` and `k`, one noise `S'` on the same space with `H_{k,k+l}(z + 2^{-k} v) = H'_l(v)` for all `l`, `v`, almost surely.
* `ae_chaosK_zoom`: then `μ^{(k)}` is `2^{-kd}` times the image of the chaos of `S'` under `v ↦ z + 2^{-k} v`. So the chaos of `-X_k` in `2^{-k}` units has the law of the chaos of `-X`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric NonposCharge NonposCharge.Proofs
open scoped ENNReal NNReal

namespace ChargeContinuity.CanHi

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

theorem exists_zoom (S : Setup K P) (k : ℝ) (z : Space d) :
    ∃ S' : Setup K P, (S'.W = fun v => S.W (noiseSim k z (LinearIsometryEquiv.refl ℝ (Space d)) v)) ∧ ∀ᵐ ω ∂P, ∀ (l : ℕ) (v : Space d), S.H k (k + l) (z + (2 : ℝ) ^ (-k) • v) ω = S'.H 0 l v ω := by
  obtain ⟨S', hS'⟩ := Setup.exists_setup (S.whiteNoise.comp_linearIsometryEquiv (noiseSim k z (LinearIsometryEquiv.refl ℝ (Space d)))) K
  refine ⟨S', hS', ae_all_iff.2 fun l => ?_⟩
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · refine Eventually.of_forall fun ω v => ?_
    simp only [add_zero, Nat.cast_zero, S.band_self, S'.band_self]
  · have hl' : (0 : ℝ) < l := by exact_mod_cast hl
    have h1 := isBandVersion_sim S k z (LinearIsometryEquiv.refl ℝ (Space d)) (lt_add_of_pos_right k hl')
    have h2 := S'.band 0 l hl'
    rw [sub_self, add_sub_cancel_left] at h1
    rw [hS'] at h2
    exact h1.ae_eq_forall h2

omit [NeZero d] in
theorem integral_affine {r : ℝ} (hr : 0 < r) (z : Space d) (g : Space d → ℝ) : ∫ y, g y = r ^ d * ∫ v, g (z + r • v) := by
  have h1 := Measure.integral_comp_smul (volume : Measure (Space d)) (fun v => g (z + v)) r
  have h2 : ∫ v, g (z + v) = ∫ y, g y := integral_add_left_eq_self g z
  rw [h1, h2, finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- **The scale rule.** -/
theorem ae_chaosK_zoom (S S' : Setup K P) (β k : ℝ) (z : Space d) (h : ∀ᵐ ω ∂P, ∀ (l : ℕ) (v : Space d), S.H k (k + l) (z + (2 : ℝ) ^ (-k) • v) ω = S'.H 0 l v ω) :
    ∀ᵐ ω ∂P, chaosK S β k ω = ENNReal.ofReal (((2 : ℝ) ^ (-k)) ^ d) • (chaos S' β ω).map fun v => z + (2 : ℝ) ^ (-k) • v := by
  have hr : (0 : ℝ) < (2 : ℝ) ^ (-k) := scale_pos (-k)
  set r := (2 : ℝ) ^ (-k) with hrdef
  let T : Space d ≃ₜ Space d := (Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft z)
  have hT : (fun v : Space d => z + r • v) = T := rfl
  filter_upwards [ae_isVagueLimitSeq_apxK S β k, ae_isVagueLimitSeq_apxK S' β 0, h] with ω h1 h2 h3
  simp only [apxK_zero, chaosK_zero] at h2
  have := h2.1
  refine h1.unique ⟨?_, fun f hf hfc => ?_⟩
  · refine ⟨fun x => ⟨T '' Metric.closedBall (T.symm x) 1, ?_, ?_⟩⟩
    · have h4 := T.isOpenMap.image_mem_nhds (Metric.closedBall_mem_nhds (T.symm x) one_pos)
      rwa [T.apply_symm_apply] at h4
    · rw [hT, Measure.smul_apply, smul_eq_mul, Measure.map_apply T.continuous.measurable (T.isClosedMap _ Metric.isClosed_closedBall).measurableSet, T.injective.preimage_image]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_closedBall _ _).measure_lt_top
  · have h4 : ∫ x, f x ∂(ENNReal.ofReal (r ^ d) • (chaos S' β ω).map fun v => z + r • v) = r ^ d * ∫ v, f (T v) ∂(chaos S' β ω) := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), hT, integral_map T.continuous.aemeasurable hf.aestronglyMeasurable, smul_eq_mul]
    rw [h4]
    refine ((h2.2 (fun v => f (T v)) (hf.comp T.continuous) (hfc.comp_homeomorph T)).const_mul (r ^ d)).congr fun n => ?_
    have h5 : ∀ (S : Setup K P) (k : ℝ) (g : Space d → ℝ), ∫ x, g x ∂(apxK S β k n ω) = ∫ x, densR S β k n x ω * g x := fun S k g => by
      rw [apxK, integral_withDensity_eq_integral_toReal_smul (continuous_densR' S β k n ω).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (ae_of_all _ fun x => by simp only [ENNReal.toReal_ofReal (densR_pos S β k n x ω).le, smul_eq_mul])
    beta_reduce
    rw [← apxK_zero, h5, h5, integral_affine hr z fun x => densR S β k n x ω * f x]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [densR, zero_add, h3 n v]; rfl

end ChargeContinuity.CanHi
