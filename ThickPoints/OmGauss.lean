import ThickPoints.SkelRT2

/-! # G10, part 1: relabelling a finite Gaussian vector; symmetry and translation invariance of the band covariance -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open scoped ENNReal RealInnerProductSpace

namespace ThickPoints.Om

/-- The vector `(h_{e(y)})_y` of a centered Gaussian vector `h` with covariance `S` is centered Gaussian with covariance `S(e(y), e(y'))`. -/
theorem map_relabel {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {S : Matrix X X ℝ} (hS : S.PosSemidef) (e : Y → X) :
    (multivariateGaussian 0 S).map (fun h => (WithLp.toLp 2 fun y => h (e y) : EuclideanSpace ℝ Y)) = multivariateGaussian 0 (S.submatrix e e) := by
  let T : EuclideanSpace ℝ X →L[ℝ] EuclideanSpace ℝ Y := LinearMap.toContinuousLinearMap
    { toFun := fun h => WithLp.toLp 2 fun y => h (e y)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hT : (fun h : EuclideanSpace ℝ X => (WithLp.toLp 2 fun y => h (e y) : EuclideanSpace ℝ Y)) = T := rfl
  rw [hT]
  apply IsGaussian.ext
  · simp only [id_eq, integral_id_multivariateGaussian]
    rw [ContinuousLinearMap.integral_id_map, integral_id_multivariateGaussian, map_zero]
    exact IsGaussian.integrable_id
  rw [← ContinuousLinearMap.toBilinForm_inj]
  refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun Y ℝ).toBasis fun i j ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply, covarianceBilin_apply_eq_cov, covariance_map]
  · have h1 (i : Y) : (fun u ↦ ⟪(EuclideanSpace.basisFun Y ℝ).toBasis i, u⟫) ∘ T = fun u : EuclideanSpace ℝ X ↦ u (e i) := by
      ext u; simp [PiLp.inner_apply]; rfl
    simp_rw [h1, covariance_eval_multivariateGaussian hS, covarianceBilin_multivariateGaussian (hS.submatrix _)]
    simp
  any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
  · fun_prop
  · exact IsGaussian.memLp_two_id

variable {d : ℕ} {K : Space d → ℝ}

theorem overlap_neg (v : Space d) : overlap K (-v) = overlap K v := by
  unfold overlap
  rw [← integral_add_right_eq_self (fun y => K y * K (y + -v)) v]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [mul_comm]

theorem bandCov_symm (s t : ℝ) (x y : Space d) : bandCov K s t x y = bandCov K s t y x := by
  unfold bandCov
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only
  rw [← overlap_neg, ← smul_neg, neg_sub]

theorem bandCov_sub (s t : ℝ) (x y z : Space d) : bandCov K s t (x - z) (y - z) = bandCov K s t x y := by
  unfold bandCov
  simp only [sub_sub_sub_cancel_right]

end ThickPoints.Om
