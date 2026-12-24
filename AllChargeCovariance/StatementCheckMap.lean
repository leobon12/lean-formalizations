import AllChargeCovariance.StatementDefs
import Mathlib.Analysis.InnerProductSpace.NormDet

/-!
# Tests of the coordinate change: `λ_φ`, identity, inverse, similarities, inversion
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set
open scoped Distributions

namespace AllChargeCovariance.ST

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U V : Opens E}

omit [FiniteDimensional ℝ E] in
theorem det_ne_zero (φ : ConformalDiffeo U V) {x : E} (hx : x ∈ U) : (fderiv ℝ φ.toFun x).det ≠ 0 :=
  right_ne_zero_of_mul_eq_one (φ.det_inv_mul hx)

omit [FiniteDimensional ℝ E] in
theorem lam_pos (φ : ConformalDiffeo U V) {x : E} (hx : x ∈ U) : 0 < φ.lam x :=
  Real.rpow_pos_of_pos (abs_pos.2 (det_ne_zero φ hx)) _

/-- `λ_{φ⁻¹}(φ(x)) · λ_φ(x) = 1`. -/
theorem lam_symm_mul (φ : ConformalDiffeo U V) {x : E} (hx : x ∈ U) : φ.symm.lam (φ.toFun x) * φ.lam x = 1 := by
  rw [ConformalDiffeo.lam, ConformalDiffeo.lam, ← Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← abs_mul]
  change |(fderiv ℝ φ.invFun (φ.toFun x)).det * _| ^ _ = 1
  rw [φ.det_inv_mul hx, abs_one, Real.one_rpow]

/-- `λ_φ(x)` is the factor of the similarity `Dφ(x)`: if `Dφ(x) = c A`, `A` a linear isometry, then `λ_φ(x) = |c|`. -/
theorem lam_eq_of_fderiv [Nontrivial E] (φ : ConformalDiffeo U V) {x : E} {c : ℝ} (A : E ≃ₗᵢ[ℝ] E)
    (h : fderiv ℝ φ.toFun x = c • (A.toLinearIsometry.toContinuousLinearMap)) (hA : |(A.toLinearEquiv : E →ₗ[ℝ] E).det| = 1) : φ.lam x = |c| := by
  have hd : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have hdet : (fderiv ℝ φ.toFun x).det = c ^ Module.finrank ℝ E * (A.toLinearEquiv : E →ₗ[ℝ] E).det := by
    rw [h]; exact LinearMap.det_smul c (A.toLinearEquiv : E →ₗ[ℝ] E)
  rw [ConformalDiffeo.lam, hdet, abs_mul, hA, mul_one, abs_pow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
    mul_one_div_cancel hd, Real.rpow_one]

/-- `q log λ_φ` is continuous on `U`, so the function part of `confPull` is a genuine integral. -/
theorem continuousOn_log_lam (q : ℝ) (φ : ConformalDiffeo U V) : ContinuousOn (fun x => q * Real.log (φ.lam x)) U := by
  have h1 : ContinuousOn (fun x => (fderiv ℝ φ.toFun x).det) U :=
    (contDiff_det.comp_contDiffOn (φ.smooth.fderiv_of_isOpen U.isOpen (by simp))).continuousOn
  refine continuousOn_const.mul (ContinuousOn.log ?_ fun x hx => (lam_pos φ hx).ne')
  exact h1.abs.rpow_const fun x hx => Or.inl (abs_ne_zero.2 (det_ne_zero φ hx))

/-- `U` lies in the domain of the identity; the identity map of `U`. -/
def reflDiffeo (U : Opens E) : ConformalDiffeo U U where
  toFun := id
  invFun := id
  mapsTo := mapsTo_id _
  mapsTo_inv := mapsTo_id _
  left_inv _ _ := rfl
  right_inv _ _ := rfl
  smooth := contDiffOn_id
  smooth_inv := contDiffOn_id
  conformal x _ := conformalAt_id x

/-- The transports along `φ` and `φ⁻¹` are inverse to each other. -/
theorem pushTest_symm (φ : ConformalDiffeo U V) (g : 𝓓(V, ℝ)) : φ.pushTest (φ.symm.pushTest g) = g := by
  ext y
  rw [φ.pushTest_apply]
  by_cases hy : y ∈ V
  · rw [φ.pushFun_of_mem _ hy, φ.symm.pushTest_apply, φ.symm.pushFun_of_mem _ (φ.mapsTo_inv hy)]
    change |(fderiv ℝ φ.invFun y).det| * (|(fderiv ℝ φ.toFun (φ.invFun y)).det| * g (φ.toFun (φ.invFun y))) = g y
    have h := φ.det_inv_mul (φ.mapsTo_inv hy)
    rw [φ.right_inv y hy] at h ⊢
    rw [← mul_assoc, ← abs_mul, h, abs_one, one_mul]
  · rw [φ.pushFun_of_notMem _ hy, image_eq_zero_of_notMem_tsupport fun h => hy (g.tsupport_subset h)]

section Field
variable [MeasureSpace E] [BorelSpace E]

omit [MeasureSpace E] [BorelSpace E] in
theorem compDist_apply (φ : ConformalDiffeo U V) (h : 𝓓'(V, ℝ)) (g : 𝓓(U, ℝ)) : compDist φ h g = h (φ.pushTest g) := rfl

omit [MeasureSpace E] [BorelSpace E] in
theorem compDist_symm (φ : ConformalDiffeo U V) (h : 𝓓'(U, ℝ)) : compDist φ (compDist φ.symm h) = h := by
  ext g
  rw [compDist_apply, compDist_apply]
  exact congrArg h (pushTest_symm φ.symm g)

variable [IsLocallyFiniteMeasure (volume : Measure E)]

/-- `⟨h ∘ φ + q log λ_φ, g⟩ = ⟨h, |det D(φ⁻¹)| (g ∘ φ⁻¹)⟩ + ∫ g(x) q log λ_φ(x) dx`. -/
theorem confPull_apply (q : ℝ) (φ : ConformalDiffeo U V) (h : 𝓓'(V, ℝ)) (g : 𝓓(U, ℝ)) :
    confPull q φ h g = h (φ.pushTest g) + ∫ x, g x * (q * Real.log (φ.lam x)) := by
  have hl : LocallyIntegrableOn (fun x => q * Real.log (φ.lam x)) U volume :=
    (continuousOn_log_lam q φ).locallyIntegrableOn U.isOpen.measurableSet
  change compDist φ h g + Distribution.ofFun U _ volume ⊤ g = _
  rw [Distribution.ofFun_apply hl]; rfl

omit [IsLocallyFiniteMeasure (volume : Measure E)] in
/-- **The identity map**: `h^{id} = h`. -/
theorem confPush_refl (q : ℝ) (h : 𝓓'(U, ℝ)) : confPush q (reflDiffeo U) h = h := by
  have h1 : (fun x => q * Real.log ((reflDiffeo U).symm.lam x)) = (0 : E → ℝ) := by
    funext x
    have : fderiv ℝ (id : E → E) x = ContinuousLinearMap.id ℝ E := fderiv_id
    change q * Real.log (|(fderiv ℝ (id : E → E) x).det| ^ _) = 0
    rw [this]
    simp [ContinuousLinearMap.det]
  have h2 : ∀ g : 𝓓(U, ℝ), (reflDiffeo U).symm.pushTest g = g := fun g => by
    have h := pushTest_symm (reflDiffeo U) g
    have h3 : (reflDiffeo U).pushTest = (reflDiffeo U).symm.pushTest := rfl
    ext y
    rw [ConformalDiffeo.pushTest_apply]
    by_cases hy : y ∈ U
    · rw [ConformalDiffeo.pushFun_of_mem _ _ hy]
      change |(fderiv ℝ (id : E → E) y).det| * g y = g y
      rw [show fderiv ℝ (id : E → E) y = ContinuousLinearMap.id ℝ E from fderiv_id]
      simp [ContinuousLinearMap.det]
    · rw [ConformalDiffeo.pushFun_of_notMem _ _ hy, image_eq_zero_of_notMem_tsupport fun h => hy (g.tsupport_subset h)]
  rw [confPush, confPull, h1, Distribution.ofFun_zero, add_zero]
  ext g
  exact congrArg h (h2 g)

/-- **Section 9**: `(h^φ)^{φ⁻¹} = h`. -/
theorem confPush_symm_confPush [(volume : Measure E).IsAddHaarMeasure] (q : ℝ) (φ : ConformalDiffeo U V) (h : 𝓓'(U, ℝ)) :
    confPush q φ.symm (confPush q φ h) = h := by
  change confPull q φ (confPull q φ.symm h) = h
  ext g
  rw [confPull_apply, confPull_apply]
  have e1 : φ.symm.pushTest (φ.pushTest g) = g := pushTest_symm φ.symm g
  have hV : V = φ.toFun '' (U : Set E) := by
    ext y; exact ⟨fun hy => ⟨_, φ.mapsTo_inv hy, φ.right_inv y hy⟩, fun ⟨x, hx, e⟩ => e ▸ φ.mapsTo hx⟩
  have e2 : ∫ y, φ.pushTest g y * (q * Real.log (φ.symm.lam y)) = ∫ x, g x * (-(q * Real.log (φ.lam x))) := by
    have hL := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := (V : Set E))
      (f := fun y => φ.pushTest g y * (q * Real.log (φ.symm.lam y))) fun y hy => by
        rw [φ.pushTest_apply, φ.pushFun_of_notMem _ hy, zero_mul]
    have hR := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := (U : Set E))
      (f := fun x => g x * (-(q * Real.log (φ.lam x)))) fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hx (g.tsupport_subset h), zero_mul]
    rw [← hL, ← hR, hV,
      integral_image_eq_integral_abs_det_fderiv_smul volume U.isOpen.measurableSet (fun x hx => (φ.hasFDerivAt hx).hasFDerivWithinAt)
        fun x hx y hy e => by rw [← φ.left_inv x hx, e, φ.left_inv y hy]]
    refine setIntegral_congr_fun U.isOpen.measurableSet fun x hx => ?_
    have h1 := φ.det_inv_mul hx
    have h2 := lam_symm_mul φ hx
    have h3 : Real.log (φ.symm.lam (φ.toFun x)) = -Real.log (φ.lam x) := by
      rw [eq_neg_iff_add_eq_zero, ← Real.log_mul (left_ne_zero_of_mul_eq_one h2) (right_ne_zero_of_mul_eq_one h2), h2, Real.log_one]
    simp only [smul_eq_mul]
    rw [φ.pushTest_apply, φ.pushFun_of_mem _ (φ.mapsTo hx), φ.left_inv x hx, h3]
    have h4 : |(fderiv ℝ φ.toFun x).det| * |(fderiv ℝ φ.invFun (φ.toFun x)).det| = 1 := by rw [← abs_mul, mul_comm, h1, abs_one]
    linear_combination (g x * (q * -Real.log (φ.lam x))) * h4
  rw [e1, e2]
  simp only [mul_neg, integral_neg, neg_add_cancel_right]

end Field
end AllChargeCovariance.ST
