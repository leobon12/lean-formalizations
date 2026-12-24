import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The exponential of a small skew operator (step M2)

`exists_isometry`: `D` a bounded operator of a real Hilbert space with `‖D‖ ≤ κ ≤ 1/2`; `O = exp (D - D*)` is an isometry onto,
`‖O h - h‖ ≤ 4κ‖h‖`, and `‖O h - h - D h‖ ≤ 4κ²‖h‖` where `D* h = 0`.
-/

set_option autoImplicit false

open ContinuousLinearMap

namespace ThickPoints.Qb

theorem norm_exp_sub_one_sub_le {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] (x : A) :
    ‖NormedSpace.exp x - 1 - x‖ ≤ Real.exp ‖x‖ - 1 - ‖x‖ := by
  have h1 : HasSum (fun n : ℕ => ((n + 2).factorial⁻¹ : ℝ) • x ^ (n + 2)) (NormedSpace.exp x - 1 - x) := by
    have h := (hasSum_nat_add_iff' 2).2 (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x)
    simpa [Finset.sum_range_succ, sub_sub] using h
  have h2 : HasSum (fun n : ℕ => ((n + 2).factorial⁻¹ : ℝ) • ‖x‖ ^ (n + 2)) (Real.exp ‖x‖ - 1 - ‖x‖) := by
    have h := (hasSum_nat_add_iff' 2).2 (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖x‖)
    rw [← Real.exp_eq_exp_ℝ] at h
    simpa [Finset.sum_range_succ, sub_sub] using h
  refine h1.norm_le_of_bounded h2 fun n => ?_
  rw [norm_smul, smul_eq_mul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_pow_le' x (by omega)) (by positivity)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem exists_isometry (D : H →L[ℝ] H) {κ : ℝ} (hD : ‖D‖ ≤ κ) (hκ : κ ≤ 1 / 2) :
    ∃ O : H ≃ₗᵢ[ℝ] H, (∀ h, ‖O h - h‖ ≤ 4 * κ * ‖h‖) ∧ (∀ h, ‖O h - h - (D h - adjoint D h)‖ ≤ 4 * κ ^ 2 * ‖h‖) := by
  let _ : NormedAlgebra ℚ (H →L[ℝ] H) := .restrictScalars ℚ ℝ _
  set T : H →L[ℝ] H := D - star D with hT
  have hs : T ∈ skewAdjoint (H →L[ℝ] H) := by rw [skewAdjoint.mem_iff, hT, star_sub, star_star, neg_sub]
  have hn : ‖T‖ ≤ 2 * κ := by
    have := norm_sub_le D (star D)
    have h : ‖star D‖ = ‖D‖ := LinearIsometryEquiv.norm_map adjoint D
    linarith
  have h0 := norm_nonneg T
  have h1 : ‖NormedSpace.exp T - 1 - T‖ ≤ ‖T‖ ^ 2 := by
    refine (norm_exp_sub_one_sub_le T).trans ((le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le ?_))
    rw [abs_of_nonneg h0]; linarith
  have h2 : ‖NormedSpace.exp T - 1‖ ≤ 2 * ‖T‖ := by
    calc ‖NormedSpace.exp T - 1‖ = ‖(NormedSpace.exp T - 1 - T) + T‖ := by rw [sub_add_cancel]
      _ ≤ ‖T‖ ^ 2 + ‖T‖ := (norm_add_le _ _).trans (by linarith)
      _ ≤ 2 * ‖T‖ := by nlinarith
  refine ⟨Unitary.linearIsometryEquiv ⟨_, NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hs⟩, fun h => ?_, fun h => ?_⟩
  · have := (NormedSpace.exp T - 1).le_opNorm h
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h))
  · have := (NormedSpace.exp T - 1 - T).le_opNorm h
    exact this.trans (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg h))

end ThickPoints.Qb
