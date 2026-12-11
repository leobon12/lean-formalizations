import ParameterizedWalk.Analysis.GreenIdentity
import BouRabeeGwynne.CoordinateLaplacian
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Mollification of a compactly supported `C¹` function (for Paper Lemma 4.B)

For `ρ` smooth with compact support and `w ∈ C¹_c`, the convolution `ρ ⋆ w` is smooth, with
`∂_e (ρ ⋆ w) = ρ ⋆ ∂_e w` and `Δ(ρ ⋆ w)(x) = ∫ ⟪∇ρ(x - y), ∇w(y)⟫ dy`.
-/

open MeasureTheory Set Filter Topology ContinuousLinearMap InnerProductSpace
open scoped Convolution Laplacian ContDiff RealInnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- The mollification `ρ ⋆ w`. -/
noncomputable abbrev moll (ρ w : Euc d → ℝ) : Euc d → ℝ := ρ ⋆[lsmul ℝ ℝ, volume] w

lemma moll_apply (ρ w : Euc d → ℝ) (x : Euc d) : moll ρ w x = ∫ t, ρ t * w (x - t) := rfl

variable {ρ w : Euc d → ℝ}

/-- `∂_e (ρ ⋆ w) = ρ ⋆ ∂_e w`. -/
lemma fderiv_moll_apply (hρ : Continuous ρ) (hwc : HasCompactSupport w) (hw : ContDiff ℝ 1 w) (x e : Euc d) :
    fderiv ℝ (moll ρ w) x e = moll ρ (fun y => fderiv ℝ w y e) x := by
  have h := hwc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) (μ := volume) hρ.locallyIntegrable hw x
  rw [h.fderiv, convolution_precompR_apply (lsmul ℝ ℝ) hρ.locallyIntegrable (hwc.fderiv ℝ)
    (hw.continuous_fderiv one_ne_zero) x e]

/-- `∂_e (ρ ⋆ g) = ∫ ∂_e ρ(t) g(x - t) dt`. -/
lemma fderiv_moll_left_apply (hρc : HasCompactSupport ρ) (hρ : ContDiff ℝ 1 ρ) {g : Euc d → ℝ}
    (hg : Continuous g) (x e : Euc d) :
    fderiv ℝ (moll ρ g) x e = ∫ t, fderiv ℝ ρ t e * g (x - t) := by
  have h := hρc.hasFDerivAt_convolution_left (lsmul ℝ ℝ) (μ := volume) hρ hg.locallyIntegrable x
  rw [h.fderiv, convolution_def, integral_apply]
  · rfl
  · exact (hρc.fderiv ℝ).convolutionExists_left _ (hρ.continuous_fderiv one_ne_zero) hg.locallyIntegrable x

lemma contDiff_moll (hρc : HasCompactSupport ρ) (hρ : ContDiff ℝ ∞ ρ) (hw : Continuous w) :
    ContDiff ℝ ∞ (moll ρ w) :=
  hρc.contDiff_convolution_left (lsmul ℝ ℝ) hρ hw.locallyIntegrable

/-- `Δ(ρ ⋆ w)(x) = ∫ ⟪∇ρ(x - y), ∇w(y)⟫ dy`. -/
theorem laplacian_moll (hρc : HasCompactSupport ρ) (hρ : ContDiff ℝ ∞ ρ) (hwc : HasCompactSupport w)
    (hw : ContDiff ℝ 1 w) (x : Euc d) :
    Δ (moll ρ w) x = ∫ y, ⟪gradient ρ (x - y), gradient w y⟫ := by
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by exact_mod_cast le_top)
  have hsmooth : ContDiff ℝ 2 (moll ρ w) :=
    by
    simpa using contDiff_infty.1 (contDiff_moll hρc hρ hw.continuous) 2
  have hgi (i : Fin d) : Continuous fun y => fderiv ℝ w y (EuclideanSpace.basisFun (Fin d) ℝ i) :=
    (hw.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hint (i : Fin d) : Integrable fun t => fderiv ℝ ρ t (EuclideanSpace.basisFun (Fin d) ℝ i) *
      fderiv ℝ w (x - t) (EuclideanSpace.basisFun (Fin d) ℝ i) := by
    have hc : Continuous fun t => fderiv ℝ ρ t (EuclideanSpace.basisFun (Fin d) ℝ i) *
        fderiv ℝ w (x - t) (EuclideanSpace.basisFun (Fin d) ℝ i) :=
      ((hρ1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        ((hgi i).comp (continuous_const.sub continuous_id))
    refine hc.integrable_of_hasCompactSupport ?_
    exact ((hρc.fderiv ℝ).comp_left (g := fun L : Euc d →L[ℝ] ℝ =>
      L (EuclideanSpace.basisFun (Fin d) ℝ i)) (by simp)).mul_right
  rw [laplacian_eq_sum_coordinate_second isOpen_univ hsmooth.contDiffOn (mem_univ x)]
  simp_rw [show ∀ i : Fin d, (fun y => fderiv ℝ (moll ρ w) y (EuclideanSpace.basisFun (Fin d) ℝ i)) =
      moll ρ (fun y => fderiv ℝ w y (EuclideanSpace.basisFun (Fin d) ℝ i)) from fun i => funext fun y =>
        fderiv_moll_apply hρ.continuous hwc hw y _]
  simp_rw [fun i : Fin d => fderiv_moll_left_apply hρc hρ1 (hgi i) x (EuclideanSpace.basisFun (Fin d) ℝ i)]
  rw [← integral_finsetSum _ fun i _ => hint i,
    ← integral_sub_left_eq_self (fun y => ⟪gradient ρ (x - y), gradient w y⟫) volume x]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [sub_sub_cancel]
  rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (gradient w (x - t))]
  simp only [gradient, toDual_symm_apply]

/-- The reflected function `y ↦ ρ(x - y)`: its gradient. -/
lemma gradient_comp_sub (hρ : ContDiff ℝ 1 ρ) (x y : Euc d) :
    gradient (fun z => ρ (x - z)) y = -gradient ρ (x - y) := by
  have h1 : HasFDerivAt ρ (fderiv ℝ ρ (x - y)) (x - y) :=
    (hρ.differentiable one_ne_zero (x - y)).hasFDerivAt
  have h2 : HasFDerivAt (fun z : Euc d => x - z) (-ContinuousLinearMap.id ℝ (Euc d)) y :=
    (hasFDerivAt_id y).const_sub x
  have h3 := h1.comp y h2
  have h4 : fderiv ℝ (fun z => ρ (x - z)) y = -fderiv ℝ ρ (x - y) := by
    have := h3.fderiv
    simp only [comp_neg, comp_id] at this
    exact this
  simp only [gradient, h4, map_neg]

end ParameterizedWalk
