import ThickPoints.HcInner
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# The quadratic forms `∫ (∂_t K)²` and `∫ (∂_v ∂_e K)²`

* `integral_fderiv_mul`: polarization, `∫ ∂_t K ∂_{t'} K = S₁ ⟪t,t'⟫`
* `integral_fderiv_fderiv_le`: `∫ (∂_w ∂_t K)² ≤ S₂ ‖w‖² ‖t‖²`
* `exists_firstDeriv`: for a radial `K` the integral `∫ (∂_v K)²` is the same for all unit vectors `v`
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open HigherDimLFPP (Rd WN IsLFPPKernel bandVec)
open NonposCharge.Proofs
open scoped RealInnerProductSpace

namespace ThickPoints.Hc

variable {d : ℕ} {S₁ S₂ : ℝ} {φ ψ K : Rd d → ℝ}

theorem integrable_mul (hφ : IsBump φ) (hψ : IsBump ψ) : Integrable fun x => φ x * ψ x :=
  (hφ.smooth.continuous.mul hψ.smooth.continuous).integrable_of_hasCompactSupport (hφ.supp.mul_right)

theorem integral_fderiv_sq (h : ∀ v : Rd d, ‖v‖ = 1 → ∫ x, (fderiv ℝ φ x v) ^ 2 = S₁) (t : Rd d) :
    ∫ x, (fderiv ℝ φ x t) ^ 2 = S₁ * ‖t‖ ^ 2 := by
  by_cases ht : t = 0
  · simp [ht]
  · have h0 : ‖t‖ ≠ 0 := norm_ne_zero_iff.2 ht
    have h1 := h (‖t‖⁻¹ • t) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0])
    simp_rw [map_smul, smul_eq_mul, mul_pow] at h1
    rw [integral_const_mul] at h1
    rw [← h1]; field_simp

theorem integral_fderiv_mul (hφ : IsBump φ) (h : ∀ v : Rd d, ‖v‖ = 1 → ∫ x, (fderiv ℝ φ x v) ^ 2 = S₁) (t t' : Rd d) :
    ∫ x, fderiv ℝ φ x t * fderiv ℝ φ x t' = S₁ * ⟪t, t'⟫ := by
  have h1 := integral_fderiv_sq h (t + t')
  have e : ∀ x, (fderiv ℝ φ x (t + t')) ^ 2 =
      fderiv ℝ φ x t * fderiv ℝ φ x t + 2 * (fderiv ℝ φ x t * fderiv ℝ φ x t') + fderiv ℝ φ x t' * fderiv ℝ φ x t' := fun x => by
    rw [map_add]; ring
  have i1 := integrable_mul (hφ.dir t) (hφ.dir t)
  have i2 := (integrable_mul (hφ.dir t) (hφ.dir t')).const_mul 2
  have i3 := integrable_mul (hφ.dir t') (hφ.dir t')
  simp_rw [e] at h1
  rw [integral_add (by exact i1.add i2) i3, integral_add i1 i2, integral_const_mul] at h1
  simp_rw [← sq] at h1
  rw [integral_fderiv_sq h, integral_fderiv_sq h, norm_add_sq_real] at h1
  linarith

theorem integral_fderiv_fderiv_le (hφ : IsBump φ)
    (h : ∀ v e : Rd d, ‖v‖ = 1 → ‖e‖ = 1 → ∫ x, (fderiv ℝ (fun y => fderiv ℝ φ y e) x v) ^ 2 ≤ S₂) (w t : Rd d) :
    ∫ x, (fderiv ℝ (fun y => fderiv ℝ φ y t) x w) ^ 2 ≤ S₂ * ‖w‖ ^ 2 * ‖t‖ ^ 2 := by
  by_cases hw : w = 0
  · simp [hw]
  by_cases ht : t = 0
  · simp [ht]
  have h0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have h0' : ‖t‖ ≠ 0 := norm_ne_zero_iff.2 ht
  have h1 := h (‖w‖⁻¹ • w) (‖t‖⁻¹ • t) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0])
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0'])
  have e : ∀ x, fderiv ℝ (fun y => fderiv ℝ φ y (‖t‖⁻¹ • t)) x (‖w‖⁻¹ • w) =
      ‖t‖⁻¹ * ‖w‖⁻¹ * fderiv ℝ (fun y => fderiv ℝ φ y t) x w := fun x => by
    simp_rw [map_smul, smul_eq_mul]
    rw [fderiv_const_mul (((hφ.dir t).smooth.differentiable (by simp)) x), smul_apply, smul_eq_mul]
    ring
  simp_rw [e, mul_pow] at h1
  rw [integral_const_mul] at h1
  have h2 : 0 < ‖w‖ ^ 2 * ‖t‖ ^ 2 := by positivity
  calc _ = ‖w‖ ^ 2 * ‖t‖ ^ 2 * ((‖t‖⁻¹ ^ 2 * ‖w‖⁻¹ ^ 2) * ∫ x, (fderiv ℝ (fun y => fderiv ℝ φ y t) x w) ^ 2) := by field_simp
    _ ≤ ‖w‖ ^ 2 * ‖t‖ ^ 2 * S₂ := mul_le_mul_of_nonneg_left h1 h2.le
    _ = _ := by ring

/-- The second derivative in the other notation. -/
theorem fderiv_fderiv_eq_iteratedFDeriv (hφ : IsBump φ) (x v e : Rd d) :
    fderiv ℝ (fun y => fderiv ℝ φ y e) x v = iteratedFDeriv ℝ 2 φ x ![v, e] := by
  rw [iteratedFDeriv_two_apply]
  have h : DifferentiableAt ℝ (fderiv ℝ φ) x := ((contDiff_infty_iff_fderiv.1 hφ.smooth).2.differentiable (by simp)) x
  have h1 := (h.hasFDerivAt.clm_apply (hasFDerivAt_const e x)).fderiv
  rw [h1]
  simp

/-- For a radial kernel the hypothesis of H2 on the first derivatives holds for some `S₁`. -/
theorem exists_firstDeriv (hK : IsLFPPKernel K) : ∃ S₁ : ℝ, ∀ v : Rd d, ‖v‖ = 1 → ∫ x, (fderiv ℝ K x v) ^ 2 = S₁ := by
  by_cases h : ∃ v : Rd d, ‖v‖ = 1
  · obtain ⟨w, hw⟩ := h
    refine ⟨∫ x, (fderiv ℝ K x w) ^ 2, fun v hv => ?_⟩
    set L : Rd d ≃ₗᵢ[ℝ] Rd d := (ℝ ∙ (v - w))ᗮ.reflection
    have hL : L v = w := Submodule.reflection_sub (hv.trans hw.symm)
    have h1 : K ∘ L = K := funext fun x => hK.radial _ _ (L.norm_map x)
    have h2 : ∀ x, fderiv ℝ K x v = fderiv ℝ K (L x) w := fun x => by
      have h3 := ((hK.contDiff.differentiable (by simp)) (L x)).hasFDerivAt.comp x L.toContinuousLinearEquiv.hasFDerivAt
      replace h3 : HasFDerivAt K _ x := h1 ▸ h3
      rw [h3.fderiv]
      show fderiv ℝ K (L x) (L v) = _
      rw [hL]
    simp_rw [h2]
    exact L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding (fun x => (fderiv ℝ K x w) ^ 2)
  · exact ⟨0, fun v hv => absurd ⟨v, hv⟩ h⟩

end ThickPoints.Hc
