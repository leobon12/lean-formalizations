import AllChargeCovariance.RotStrong
import AllChargeCovariance.StatementCheckInternal

/-!
# Theorem 1.1 for similarities of `ℝ^d`, `d ≥ 3`, every sign of the charge

`S x = r A x + b`, `r > 0`, `A` a linear isometry (determinant `1` or `-1`), as a conformal diffeomorphism: `simDiffeo hr A b`. The fields are written with `compDist` and `confPull` of
`StatementDiffeo.lean`, admissible inputs with `IsAdmissible` of `StatementField.lean`.

* `orthogonal_covariance`: `D_{g∘A}(x, y) = D_g(Ax, Ay)`;
* `similarity_covariance`: `D_{g∘S + q log λ_S}(x, y) = D_g(Sx, Sy)`;
* `similarity_covariance_internal`: the same for the internal metrics on `U` and `S(U)`, for all sets `U` on one event;
* `confPull_simDiffeo`: `g ∘ S + q log λ_S = (g(r· + b) + q log r) ∘ A`; `isAdmissible_confPull_sim`: it is admissible.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter
open PositiveQMetric LQGMetric.MetricGeometry
open scoped Distributions ENNReal

namespace AllChargeCovariance.Rot

variable {d : ℕ}

/-- The similarity `S x = r A x + b`, `A` a linear isometry, `r > 0`, as a conformal diffeomorphism of the whole space. -/
def simDiffeo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ} (hr : 0 < r) (A : E ≃ₗᵢ[ℝ] E) (b : E) : ConformalDiffeo (⊤ : Opens E) ⊤ where
  toFun x := r • A x + b
  invFun y := A.symm (r⁻¹ • (y - b))
  mapsTo _ _ := mem_univ _
  mapsTo_inv _ _ := mem_univ _
  left_inv x _ := by simp [smul_smul, hr.ne']
  right_inv x _ := by simp [smul_smul, hr.ne']
  smooth := ((A.contDiff.const_smul r).add contDiff_const).contDiffOn
  smooth_inv := (A.symm.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹)).contDiffOn
  conformal x _ := ⟨_, ((A.toContinuousLinearEquiv : E →L[ℝ] E).hasFDerivAt.const_smul r).add_const b, r, hr.ne', A.toLinearIsometry, by ext; simp⟩

theorem lam_simDiffeo (hd : 0 < d) {r : ℝ} (hr : 0 < r) (A : Space d ≃ₗᵢ[ℝ] Space d) (b x : Space d) : (simDiffeo hr A b).lam x = r := by
  have : Nontrivial (Space d) := by have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩; infer_instance
  have h1 : HasFDerivAt (fun x : Space d => r • A x + b) (r • (A.toContinuousLinearEquiv : Space d →L[ℝ] Space d)) x :=
    ((A.toContinuousLinearEquiv : Space d →L[ℝ] Space d).hasFDerivAt.const_smul r).add_const b
  rw [ST.lam_eq_of_fderiv (simDiffeo hr A b) A h1.fderiv (ST.abs_det_isometry A), abs_of_pos hr]

/-- `|det D(S⁻¹)| = r^{-d}`. -/
theorem jac_simDiffeo {r : ℝ} (hr : 0 < r) (A : Space d ≃ₗᵢ[ℝ] Space d) (b y : Space d) : |(fderiv ℝ (simDiffeo hr A b).invFun y).det| = (r ^ d)⁻¹ := by
  have h1 : HasFDerivAt (fun y : Space d => A.symm (r⁻¹ • (y - b))) ((A.symm.toContinuousLinearEquiv : Space d →L[ℝ] Space d).comp (r⁻¹ • ContinuousLinearMap.id ℝ (Space d))) y :=
    (A.symm.toContinuousLinearEquiv : Space d →L[ℝ] Space d).hasFDerivAt.comp y (((hasFDerivAt_id y).sub_const b).const_smul r⁻¹)
  have h2 : (r⁻¹ • ContinuousLinearMap.id ℝ (Space d)).det = r⁻¹ ^ d :=
    (LinearMap.det_smul r⁻¹ (LinearMap.id : Space d →ₗ[ℝ] Space d)).trans (by rw [LinearMap.det_id, mul_one, finrank_euclideanSpace_fin])
  have h3 : ((A.symm.toContinuousLinearEquiv : Space d →L[ℝ] Space d).comp (r⁻¹ • ContinuousLinearMap.id ℝ (Space d))).det =
      (A.symm.toLinearEquiv : Space d →ₗ[ℝ] Space d).det * (r⁻¹ • ContinuousLinearMap.id ℝ (Space d)).det := LinearMap.det_comp _ _
  change |(fderiv ℝ (fun y : Space d => A.symm (r⁻¹ • (y - b))) y).det| = _
  rw [h1.fderiv, h3, abs_mul, ST.abs_det_isometry, one_mul, h2, inv_pow, abs_of_pos (by positivity)]

open HigherDimLQGMetric in
theorem compDist_simDiffeo {r : ℝ} (hr : 0 < r) (A : Space d ≃ₗᵢ[ℝ] Space d) (b : Space d) (g : Distribution d) :
    compDist (simDiffeo hr A b) g = rot A (affineComp r b g) := by
  have hp : ∀ ψ : Test d, (simDiffeo hr A b).pushTest ψ = (r ^ d)⁻¹ • testAffinePull r b ((ST.isoDiffeo A).pushTest ψ) := fun ψ => by
    ext y
    rw [ConformalDiffeo.pushTest_apply, ConformalDiffeo.pushFun_of_mem _ _ (mem_univ _), jac_simDiffeo]
    change _ = (r ^ d)⁻¹ * testAffinePull r b ((ST.isoDiffeo A).pushTest ψ) y
    rw [testAffinePull_apply hr.ne', push_iso]
    rfl
  ext ψ
  rw [rot_apply, affineComp_apply]
  change g ((simDiffeo hr A b).pushTest ψ) = _
  rw [hp, map_smul]; rfl

open HigherDimLQGMetric in
/-- `g ∘ S + q log λ_S = (g(r· + b) + q log r) ∘ A`. -/
theorem confPull_simDiffeo (hd : 0 < d) (q : ℝ) {r : ℝ} (hr : 0 < r) (A : Space d ≃ₗᵢ[ℝ] Space d) (b : Space d) (g : Distribution d) :
    confPull q (simDiffeo hr A b) g = rot A (addConst (affineComp r b g) (q * Real.log r)) := by
  have hc : (fun x => q * Real.log ((simDiffeo hr A b).lam x)) = ⇑(ContinuousMap.const (Space d) (q * Real.log r)) :=
    funext fun x => by rw [lam_simDiffeo hd]; rfl
  rw [confPull, hc, rot_addConst, compDist_simDiffeo]
  rfl

/-- The coordinate change of an admissible field by a similarity is admissible. -/
theorem isAdmissible_confPull_sim (hd : 0 < d) (q : ℝ) {r : ℝ} (hr : 0 < r) (A : Space d ≃ₗᵢ[ℝ] Space d) (b : Space d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → Distribution d} (hg : IsAdmissible (E := Space d) g P) : IsAdmissible (E := Space d) (fun ω => confPull q (simDiffeo hr A b) (g ω)) P := by
  rw [ST.isAdmissible_iff_LGF] at hg ⊢
  simp only [confPull_simDiffeo hd]
  exact isLGFPlusCont_rot A (hg.affine hr b _)

section Main
variable (hd : 3 ≤ d) (K : NoiseKernel d) {ψ : ℝ} (hψ : 0 < ψ) {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongMetric ψ (setCharge K ψ) D)
include hd hψ hD

/-- **Orthogonal covariance**: almost surely `D_{g∘A}(x, y) = D_g(Ax, Ay)` for all `x, y`, for every linear isometry `A` (determinant `1` or `-1`) and every admissible field `g`. -/
theorem orthogonal_covariance (A : Space d ≃ₗᵢ[ℝ] Space d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → Distribution d)
    (hg : IsAdmissible (E := Space d) g P) : ∀ᵐ ω ∂P, ∀ x y : Space d, D (compDist (ST.isoDiffeo A) (g ω)) (x, y) = D (g ω) (A x, A y) :=
  cov_all hd K hψ hD A P g ((ST.isAdmissible_iff_LGF g P).1 hg)

/-- **Similarities**, (5) on the whole space: almost surely `D_{g∘S + q log λ_S}(x, y) = D_g(Sx, Sy)` for all `x, y`, `S x = r A x + b`. -/
theorem similarity_covariance {r : ℝ} (hr : 0 < r) (A : Space d ≃ₗᵢ[ℝ] Space d) (b : Space d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → Distribution d) (hg : IsAdmissible (E := Space d) g P) :
    ∀ᵐ ω ∂P, ∀ x y : Space d, D (confPull (setCharge K ψ) (simDiffeo hr A b) (g ω)) (x, y) = D (g ω) (r • A x + b, r • A y + b) := by
  have hg' := (ST.isAdmissible_iff_LGF g P).1 hg
  filter_upwards [cov_all hd K hψ hD A P _ (hg'.affine hr b (setCharge K ψ * Real.log r)), hD.strong.covariance P g hg' r hr b] with ω h1 h2 x y
  rw [confPull_simDiffeo (by omega), h1, h2]

/-- **Similarities, internal metrics**: almost surely, for all sets `U` and all `x, y`, the internal distance of `D_{g∘S + q log λ_S}` in `U` from `x` to `y` is the one of `D_g` in `S(U)` from `Sx` to `Sy`. -/
theorem similarity_covariance_internal {r : ℝ} (hr : 0 < r) (A : Space d ≃ₗᵢ[ℝ] Space d) (b : Space d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → Distribution d) (hg : IsAdmissible (E := Space d) g P) : ∀ᵐ ω ∂P, ∀ (U : Set (Space d)) (x y : Space d),
      intDist (D (confPull (setCharge K ψ) (simDiffeo hr A b) (g ω))).toExtMetric U x y =
        intDist (D (g ω)).toExtMetric ((fun z => r • A z + b) '' U) (r • A x + b) (r • A y + b) := by
  filter_upwards [similarity_covariance hd K hψ hD hr A b P g hg] with ω h U x y
  let M := (D (confPull (setCharge K ψ) (simDiffeo hr A b) (g ω))).toExtMetric
  let N := (D (g ω)).toExtMetric
  let S : Space d ≃ Space d := ⟨(simDiffeo hr A b).toFun, (simDiffeo hr A b).invFun, fun x => (simDiffeo hr A b).left_inv x (mem_univ _),
    fun x => (simDiffeo hr A b).right_inv x (mem_univ _)⟩
  let e : M.Space ≃ N.Space := S
  have h1 := internalEDist_image_of_edist_eq e one_ne_zero ENNReal.one_ne_top (fun a b => by rw [one_mul]; exact (h a b).symm) (M.pt '' U) (M.pt x) (M.pt y)
  rw [one_mul] at h1
  refine h1.symm.trans ?_
  have h2 : e '' (M.pt '' U) = N.pt '' ((fun z => r • A z + b) '' U) := by
    rw [image_image, image_image]; rfl
  rw [h2]; rfl

end Main

end AllChargeCovariance.Rot
