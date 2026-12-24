import ThickPoints.QkDefs
import AllChargeCovariance.StatementDiffeo

/-!
# Step M13, finite dimension: square roots of determinants near `1`

`g(B) = |det(1+B)|^{1/2}` is smooth near `0` and `g(0) = 1`; so `g(B) = 1 + O(|B|)` and `g(B) + g(B') = 2 + O(|B+B'| + |B|² + |B'|²)`. For `L` with `LᵀL = 1 + E`: `|det L|^{1/2} = 1 + O(|E|)`.
-/

set_option autoImplicit false
noncomputable section
open Set Metric Filter Topology
open scoped RealInnerProductSpace NNReal

namespace ThickPoints.Qk

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Second-order Taylor bound for a `C²` function. -/
theorem taylor_two {g : E → ℝ} {x : E} (hg : ContDiffAt ℝ 2 g x) : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ y, ‖y - x‖ ≤ δ → |g y - g x - fderiv ℝ g x (y - x)| ≤ C * ‖y - x‖ ^ 2 := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ g) x := hg.fderiv_right (by norm_num)
  obtain ⟨K, t, ht, hK⟩ := h1.exists_lipschitzOnWith
  have h2 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y := (hg.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  obtain ⟨δ, hδ, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem ht h2)
  refine ⟨K, δ, K.2, hδ, fun y hy => ?_⟩
  have hsub : closedBall x ‖y - x‖ ⊆ t ∩ {y | DifferentiableAt ℝ g y} := (closedBall_subset_closedBall hy).trans hb
  have h3 := (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_fderiv_le' (f := g) (φ := fderiv ℝ g x) (C := K * ‖y - x‖) (fun z hz => (hsub hz).2) (fun z hz => ?_)
    (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_iff_norm.2 le_rfl)
  · rw [Real.norm_eq_abs] at h3; exact h3.trans_eq (by ring)
  · have h4 := hK.dist_le_mul z (hsub hz).1 x (mem_of_mem_nhds ht)
    rw [dist_eq_norm] at h4
    exact h4.trans (mul_le_mul_of_nonneg_left (mem_closedBall.1 hz) K.2)

/-- First-order and even second-order bounds. -/
theorem taylor_pack {g : E → ℝ} (hg : ContDiffAt ℝ 2 g 0) : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ (∀ y, ‖y‖ ≤ δ → |g y - g 0| ≤ C * ‖y‖) ∧
    ∀ y y', ‖y‖ ≤ δ → ‖y'‖ ≤ δ → |g y + g y' - 2 * g 0| ≤ C * (‖y + y'‖ + ‖y‖ ^ 2 + ‖y'‖ ^ 2) := by
  obtain ⟨C, δ, hC, hδ, h⟩ := taylor_two hg
  simp only [sub_zero] at h
  set l := fderiv ℝ g 0
  have hl := norm_nonneg l
  refine ⟨C * δ + ‖l‖ + C, δ, by positivity, hδ, fun y hy => ?_, fun y y' hy hy' => ?_⟩
  · have h1 := h y hy
    have h2 := l.le_opNorm y
    rw [Real.norm_eq_abs] at h2
    have h3 : C * ‖y‖ ^ 2 ≤ C * δ * ‖y‖ := by rw [sq, mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy (norm_nonneg _)) hC
    have h4 : 0 ≤ C * ‖y‖ := by positivity
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  · have h1 := h y hy
    have h1' := h y' hy'
    have h2 := l.le_opNorm (y + y')
    rw [Real.norm_eq_abs, map_add] at h2
    have h3 : 0 ≤ C * δ * (‖y + y'‖ + ‖y‖ ^ 2 + ‖y'‖ ^ 2) := by positivity
    have h4 : 0 ≤ ‖l‖ * (‖y‖ ^ 2 + ‖y'‖ ^ 2) := by positivity
    have h5 : 0 ≤ C * ‖y + y'‖ := by positivity
    rw [abs_le] at h1 h1' h2 ⊢
    constructor <;> linarith

variable [FiniteDimensional ℝ E]

theorem contDiffAt_absDet : ContDiffAt ℝ 2 (fun B : E →L[ℝ] E => |(1 + B).det|) 0 := by
  have h1 : ContDiff ℝ 2 fun B : E →L[ℝ] E => (1 + B).det := by
    have h0 : ContDiff ℝ 2 fun B : E →L[ℝ] E => B.det := by exact_mod_cast contDiff_infty.1 (AllChargeCovariance.contDiff_det (E := E)) 2
    exact h0.comp (contDiff_const.add contDiff_id)
  exact h1.contDiffAt.abs (by simp [ContinuousLinearMap.det])

theorem contDiffAt_sqrtDet : ContDiffAt ℝ 2 (fun B : E →L[ℝ] E => √|(1 + B).det|) 0 := contDiffAt_absDet.sqrt (by simp [ContinuousLinearMap.det])

omit [FiniteDimensional ℝ E] in
theorem sqrtDet_zero : √|(1 + (0 : E →L[ℝ] E)).det| = 1 := by simp [ContinuousLinearMap.det]

theorem contDiffAt_sqrtDet2 : ContDiffAt ℝ 2 (fun B : E →L[ℝ] E => √√|(1 + B).det|) 0 := contDiffAt_sqrtDet.sqrt (by simp [ContinuousLinearMap.det])

/-- `|det L|² = det(LᵀL)`. -/
theorem absDet_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] (L : E →L[ℝ] E) : |L.det| = √|((ContinuousLinearMap.adjoint L).comp L).det| := by
  have h1 : ((ContinuousLinearMap.adjoint L).comp L).det = L.det * L.det := by
    have h2 : (ContinuousLinearMap.adjoint L).det = L.det := by
      let b := stdOrthonormalBasis ℝ E
      rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_toMatrix b.toBasis, ← LinearMap.det_toMatrix b.toBasis]
      have h3 : ((ContinuousLinearMap.adjoint L : E →L[ℝ] E) : E →ₗ[ℝ] E) = LinearMap.adjoint (L : E →ₗ[ℝ] E) := rfl
      rw [h3, LinearMap.toMatrix_adjoint, Matrix.det_conjTranspose, star_trivial]
    rw [ContinuousLinearMap.det] at h2 ⊢
    exact (LinearMap.det_comp _ _).trans (by rw [h2])
  rw [h1, abs_mul_self, ← sq, Real.sqrt_sq_eq_abs]

omit [FiniteDimensional ℝ E] in
theorem det_mul_eq (L B : E →L[ℝ] E) : √|(L.comp (1 + B)).det| = √|L.det| * √|(1 + B).det| := by
  rw [← Real.sqrt_mul (abs_nonneg _), ← abs_mul]
  congr 2
  exact LinearMap.det_comp _ _

end ThickPoints.Qk
