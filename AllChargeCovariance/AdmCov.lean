import AllChargeCovariance.StatementCheckField
import AllChargeCovariance.StatementCheckMap
import AllChargeCovariance.MoebiusFinal
import HigherDimLQGMetric.Markov.LogPot

/-!
# The covariance of the pulled back field, part 1

`θ : B → U` is a conformal diffeomorphism between open sets of `ℝ^d`, `d ≥ 3`, `B` connected. For test functions `ψ, χ` on `B` with integral zero, the
logarithmic covariance of `θ.pushTest ψ`, `θ.pushTest χ` is the one of `ψ, χ`: by the Möbius identity the kernels differ by a function of `x` plus a function of `y`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter
open PositiveQMetric
open scoped Distributions

namespace AllChargeCovariance.Adm

variable {d : ℕ} {B U : Opens (Space d)}

theorem test_zero {W : Opens (Space d)} (ψ : 𝓓(W, ℝ)) {x : Space d} (hx : x ∉ W) : ψ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (ψ.tsupport_subset h)

/-- Change of variables `y = θ(x)`, for every function `G`. -/
theorem integral_push (θ : ConformalDiffeo B U) (ψ : 𝓓(B, ℝ)) (G : Space d → ℝ) :
    ∫ y, θ.pushTest ψ y * G y = ∫ x, ψ x * G (θ.toFun x) := by
  have hB : (B : Set (Space d)) = θ.invFun '' (U : Set (Space d)) := by
    ext x; exact ⟨fun hx => ⟨_, θ.mapsTo hx, θ.left_inv x hx⟩, fun ⟨y, hy, e⟩ => e ▸ θ.mapsTo_inv hy⟩
  have hL := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := (U : Set (Space d)))
    (f := fun y => θ.pushTest ψ y * G y) fun y hy => by rw [θ.pushTest_apply, θ.pushFun_of_notMem _ hy, zero_mul]
  have hR := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := (B : Set (Space d)))
    (f := fun x => ψ x * G (θ.toFun x)) fun x hx => by rw [test_zero ψ hx, zero_mul]
  rw [← hL, ← hR, hB, integral_image_eq_integral_abs_det_fderiv_smul volume U.isOpen.measurableSet
    (fun y hy => (θ.hasFDerivAt_inv hy).hasFDerivWithinAt) fun x hx y hy e => by rw [← θ.right_inv x hx, e, θ.right_inv y hy]]
  refine setIntegral_congr_fun U.isOpen.measurableSet fun y hy => ?_
  simp only [smul_eq_mul]
  rw [θ.pushTest_apply, θ.pushFun_of_mem _ hy, θ.right_inv y hy, mul_assoc]

theorem integral_push_one (θ : ConformalDiffeo B U) (ψ : 𝓓(B, ℝ)) : ∫ y, θ.pushTest ψ y = ∫ x, ψ x := by
  simpa using integral_push θ ψ fun _ => 1

theorem isConformalOn (θ : ConformalDiffeo B U) : Moebius.IsConformalOn (B : Set (Space d)) θ.toFun := by
  refine ⟨θ.smooth.of_le (show ((4 : ℕ∞) : WithTop ℕ∞) ≤ _ from WithTop.coe_le_coe.2 le_top), fun x hx => ?_⟩
  obtain ⟨c, hc, O, hO⟩ := conformalAt_iff_isConformalMap_fderiv.1 (θ.conformal x hx)
  rcases lt_or_gt_of_ne hc with h | h
  · refine ⟨-c, neg_pos.2 h, (LinearIsometryEquiv.neg ℝ).toLinearIsometry.comp O, ?_⟩
    rw [hO]; ext1 v; simp
  · exact ⟨c, h, O, hO⟩

/-- The Möbius identity for the logarithmic kernel. -/
theorem log_moebius (hd : 3 ≤ d) (hB : IsPreconnected (B : Set (Space d))) (θ : ConformalDiffeo B U) {u v : Space d} (hu : u ∈ B) (hv : v ∈ B)
    (huv : u ≠ v) : Real.log ‖θ.toFun u - θ.toFun v‖ = Real.log ‖u - v‖ + (Real.log (θ.lam u) + Real.log (θ.lam v)) / 2 := by
  have h := Moebius.moebius_identity hd B.isOpen hB (isConformalOn θ) u hu v hv
  have hl : ∀ x, θ.lam x = |(fderiv ℝ θ.toFun x).det| ^ (1 / (d : ℝ)) := fun x => by
    rw [ConformalDiffeo.lam, finrank_euclideanSpace_fin]
  rw [← hl, ← hl] at h
  have h1 := (ST.lam_pos θ hu).ne'
  have h2 := (ST.lam_pos θ hv).ne'
  have h3 : ‖u - v‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 huv)
  have h4 := congrArg Real.log h
  rw [Real.log_pow, Real.log_mul (mul_ne_zero h1 h2) (pow_ne_zero 2 h3), Real.log_mul h1 h2, Real.log_pow] at h4
  push_cast at h4
  linarith

theorem integrable_mul_log_lam (θ : ConformalDiffeo B U) (χ : 𝓓(B, ℝ)) : Integrable fun v => χ v * Real.log (θ.lam v) := by
  have hl : ContinuousOn (fun v => Real.log (θ.lam v)) (tsupport χ) := by
    simpa using (ST.continuousOn_log_lam 1 θ).mono χ.tsupport_subset
  have h := (χ.continuous.continuousOn.mul hl).integrableOn_compact (μ := volume) χ.hasCompactSupport.isCompact
  refine (integrableOn_iff_integrable_of_support_subset fun v hv => ?_).1 h
  exact subset_tsupport _ (left_ne_zero_of_mul hv)

theorem integrable_mul_log (hd : 1 ≤ d) (χ : 𝓓(B, ℝ)) (u : Space d) : Integrable fun v => χ v * -Real.log ‖u - v‖ := by
  have h1 : LocallyIntegrable (fun v : Space d => Real.log ‖u - v‖) volume := by
    have h0 := HigherDimLQGMetric.markov_locallyIntegrable_log_norm hd
    rw [locallyIntegrable_iff] at h0 ⊢
    intro K hK
    have h2 := h0 ((fun v => u - v) '' K) (hK.image (by fun_prop))
    have hm : MeasurePreserving (fun v : Space d => u - v) volume volume := Measure.measurePreserving_sub_left volume u
    have h3 := (hm.integrableOn_comp_preimage (MeasurableEquiv.subLeft u).measurableEmbedding).2 h2
    refine h3.mono_set (subset_preimage_image _ _)
  have h := (h1.neg.integrable_smul_left_of_hasCompactSupport χ.continuous χ.hasCompactSupport)
  simpa using h

/-- **The covariance does not change.** -/
theorem logCov_push (hd : 3 ≤ d) (hB : IsPreconnected (B : Set (Space d))) (θ : ConformalDiffeo B U) (ψ χ : 𝓓(B, ℝ)) (hψ : ∫ x, ψ x = 0)
    (hχ : ∫ x, χ x = 0) : ∫ x, ∫ y, θ.pushTest ψ x * (-Real.log ‖x - y‖) * θ.pushTest χ y = ∫ x, ∫ y, ψ x * (-Real.log ‖x - y‖) * χ y := by
  have : NeZero d := ⟨by omega⟩
  have : Nontrivial (Space d) := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have h1 : ∀ x, ∫ y, θ.pushTest ψ x * (-Real.log ‖x - y‖) * θ.pushTest χ y = θ.pushTest ψ x * ∫ v, χ v * -Real.log ‖x - θ.toFun v‖ := fun x => by
    rw [← integral_push θ χ fun y => -Real.log ‖x - y‖, ← integral_const_mul]
    congr 1; funext y; ring
  have h2 : ∀ x, ∫ y, ψ x * (-Real.log ‖x - y‖) * χ y = ψ x * ∫ v, χ v * -Real.log ‖x - v‖ := fun x => by
    rw [← integral_const_mul]
    congr 1; funext y; ring
  simp only [h1, h2]
  rw [integral_push θ ψ fun x => ∫ v, χ v * -Real.log ‖x - θ.toFun v‖]
  set c := ∫ v, χ v * Real.log (θ.lam v) with hc
  have h3 : ∀ u, ψ u * ∫ v, χ v * -Real.log ‖θ.toFun u - θ.toFun v‖ = ψ u * (∫ v, χ v * -Real.log ‖u - v‖) - c / 2 * ψ u := by
    intro u
    by_cases hu : u ∈ B
    · have h4 : ∫ v, χ v * -Real.log ‖θ.toFun u - θ.toFun v‖ =
          ∫ v, (χ v * -Real.log ‖u - v‖ - (Real.log (θ.lam u) / 2) * χ v - (1 / 2) * (χ v * Real.log (θ.lam v))) := by
        refine integral_congr_ae ?_
        filter_upwards [(measure_eq_zero_iff_ae_notMem.1 (measure_singleton u) : ∀ᵐ v ∂(volume : Measure (Space d)), v ∉ ({u} : Set (Space d)))] with v hv
        by_cases hvB : v ∈ B
        · rw [log_moebius hd hB θ hu hvB fun h => hv h.symm]; ring
        · rw [test_zero χ hvB]; ring
      rw [h4, integral_sub, integral_sub, integral_const_mul, integral_const_mul, hχ, ← hc]
      · ring
      · exact integrable_mul_log (by omega) χ u
      · exact (χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport).const_mul _
      · exact (integrable_mul_log (by omega) χ u).sub ((χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport).const_mul _)
      · exact (integrable_mul_log_lam θ χ).const_mul _
    · rw [test_zero ψ hu]; ring
  simp only [h3]
  have hcont : Continuous fun u => ∫ v, χ v * -Real.log ‖u - v‖ := by
    have h5 := (HigherDimLQGMetric.markov_contDiff_logPot (d := d) (by omega)
      (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := B) (Ω₂ := ⊤) χ)).continuous
    refine h5.congr fun u => ?_
    rw [HigherDimLQGMetric.markovLogPot]
    congr 1; funext v
    rw [ST.coe_mono le_top, mul_comm]
  rw [integral_sub, integral_const_mul, hψ, mul_zero, sub_zero]
  · exact (ψ.continuous.mul hcont).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_right
  · exact (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).const_mul _

end AllChargeCovariance.Adm
