import AllChargeCovariance.StatementCheckField
import AllChargeCovariance.StatementCheckForms
import HigherDimLQGMetric.Field.Affine
import HigherDimLQGMetric.Field.Measurable

/-!
# Fields under linear isometries of `ℝ^d`

`g ∘ A` for a linear isometry `A` (determinant `1` or `-1`) is `compDist (isoDiffeo A) g`: `⟨g ∘ A, ψ⟩ = ⟨g, ψ ∘ A⁻¹⟩`. The class of admissible fields is invariant (`isAdmissible_rot`): the covariance
`-log|x - y|` and the Lebesgue measure are, and nothing is said about the additive constant. Model: `PlaneConjField.lean`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter
open PositiveQMetric
open scoped Distributions ENNReal

namespace AllChargeCovariance.Rot

variable {d : ℕ}

/-- `g ∘ A`. -/
abbrev rot (A : Space d ≃ₗᵢ[ℝ] Space d) (g : Distribution d) : Distribution d := compDist (ST.isoDiffeo A) g

/-- `A⁻¹(U)`. -/
def preO (A : Space d ≃ₗᵢ[ℝ] Space d) (U : Opens (Space d)) : Opens (Space d) := ⟨A ⁻¹' (U : Set (Space d)), U.isOpen.preimage A.continuous⟩

/-- `A : A⁻¹(U) → U`. -/
def isoOn (A : Space d ≃ₗᵢ[ℝ] Space d) (U : Opens (Space d)) : ConformalDiffeo (preO A U) U where
  toFun := A
  invFun := A.symm
  mapsTo _ hx := hx
  mapsTo_inv y hy := by change A (A.symm y) ∈ U; rwa [A.apply_symm_apply]
  left_inv x _ := A.symm_apply_apply x
  right_inv x _ := A.apply_symm_apply x
  smooth := A.contDiff.contDiffOn
  smooth_inv := A.symm.contDiff.contDiffOn
  conformal x _ := ⟨_, (A.toContinuousLinearEquiv : Space d →L[ℝ] Space d).hasFDerivAt, 1, one_ne_zero, A.toLinearIsometry, by ext; simp⟩

theorem abs_det_fderiv (A : Space d ≃ₗᵢ[ℝ] Space d) (y : Space d) : |(fderiv ℝ A y).det| = 1 := by
  have h : fderiv ℝ A y = (A.toContinuousLinearEquiv : Space d →L[ℝ] Space d) := (A.toContinuousLinearEquiv : Space d →L[ℝ] Space d).hasFDerivAt.fderiv
  rw [h]
  exact ST.abs_det_isometry A

theorem push_iso (A : Space d ≃ₗᵢ[ℝ] Space d) (ψ : Test d) (y : Space d) : (ST.isoDiffeo A).pushTest ψ y = ψ (A.symm y) := by
  rw [ConformalDiffeo.pushTest_apply, ConformalDiffeo.pushFun_of_mem _ _ (mem_univ _)]
  change |(fderiv ℝ A.symm y).det| * ψ (A.symm y) = _
  rw [abs_det_fderiv, one_mul]

theorem push_isoOn (A : Space d ≃ₗᵢ[ℝ] Space d) (U : Opens (Space d)) (ψ : 𝓓(preO A U, ℝ)) (y : Space d) : (isoOn A U).pushTest ψ y = ψ (A.symm y) := by
  rw [ConformalDiffeo.pushTest_apply]
  by_cases hy : y ∈ U
  · rw [ConformalDiffeo.pushFun_of_mem _ _ hy]
    change |(fderiv ℝ A.symm y).det| * ψ (A.symm y) = _
    rw [abs_det_fderiv, one_mul]
  · rw [ConformalDiffeo.pushFun_of_notMem _ _ hy]
    refine (image_eq_zero_of_notMem_tsupport fun h => hy ?_).symm
    have h1 : A (A.symm y) ∈ U := ψ.tsupport_subset h
    rwa [A.apply_symm_apply] at h1

theorem rot_apply (A : Space d ≃ₗᵢ[ℝ] Space d) (g : Distribution d) (ψ : Test d) : rot A g ψ = g ((ST.isoDiffeo A).pushTest ψ) := rfl

theorem rot_congr {A : Space d ≃ₗᵢ[ℝ] Space d} {g : Distribution d} {ψ χ : Test d} (h : ∀ x, χ x = ψ (A.symm x)) : rot A g ψ = g χ := by
  rw [rot_apply]; congr 1; ext x; rw [push_iso, h]

theorem rot_refl (g : Distribution d) : rot (LinearIsometryEquiv.refl ℝ _) g = g := by
  ext ψ; exact rot_congr fun _ => rfl

/-- `g ∘ (A B) = (g ∘ A) ∘ B`. -/
theorem rot_mul (A B : Space d ≃ₗᵢ[ℝ] Space d) (g : Distribution d) : rot (A * B) g = rot B (rot A g) := by
  ext ψ
  rw [rot_apply B, rot_apply A]
  refine rot_congr fun x => ?_
  rw [push_iso, push_iso]; rfl

theorem rot_add (A : Space d ≃ₗᵢ[ℝ] Space d) (g k : Distribution d) : rot A (g + k) = rot A g + rot A k := rfl
theorem rot_sub (A : Space d ≃ₗᵢ[ℝ] Space d) (g k : Distribution d) : rot A (g - k) = rot A g - rot A k := rfl

/-- `A` as a continuous map. -/
def cA (A : Space d ≃ₗᵢ[ℝ] Space d) : C(Space d, Space d) := ⟨A, A.continuous⟩

theorem integral_iso (A : Space d ≃ₗᵢ[ℝ] Space d) (F : Space d → ℝ) : ∫ x, F (A x) = ∫ x, F x :=
  A.measurePreserving.integral_comp A.toHomeomorph.measurableEmbedding F

open HigherDimLQGMetric in
theorem rot_ofCont (A : Space d ≃ₗᵢ[ℝ] Space d) (f : C(Space d, ℝ)) : rot A (ofCont f) = ofCont (f.comp (cA A)) := by
  ext ψ
  rw [rot_apply, ofCont_apply, ofCont_apply, ← integral_iso A]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [push_iso, A.symm_apply_apply]; rfl

open HigherDimLQGMetric in
theorem rot_addFun (A : Space d ≃ₗᵢ[ℝ] Space d) (g : Distribution d) (f : C(Space d, ℝ)) : rot A (addFun g f) = addFun (rot A g) (f.comp (cA A)) := by
  rw [addFun, addFun, rot_add, rot_ofCont]

open HigherDimLQGMetric in
theorem rot_addConst (A : Space d ≃ₗᵢ[ℝ] Space d) (g : Distribution d) (c : ℝ) : rot A (addConst g c) = addConst (rot A g) c := by
  rw [addConst, addConst, rot_addFun]; rfl

open HigherDimLQGMetric in
/-- `g(r·+Az) ∘ A = (g ∘ A)(r·+z)`. -/
theorem rot_affineComp (A : Space d ≃ₗᵢ[ℝ] Space d) {r : ℝ} (hr : 0 < r) (z : Space d) (g : Distribution d) :
    rot A (affineComp r (A z) g) = affineComp r z (rot A g) := by
  ext ψ
  rw [rot_apply, affineComp_apply, affineComp_apply, rot_apply]
  congr 2
  ext x
  rw [push_iso, testAffinePull_apply hr.ne', testAffinePull_apply hr.ne', push_iso]
  congr 1
  simp [map_smul, map_sub]

theorem measurable_rot (A : Space d ≃ₗᵢ[ℝ] Space d) : Measurable (rot A) :=
  HigherDimLQGMetric.measurable_distOn_iff.2 fun _ => HigherDimLQGMetric.measurable_distOn_apply _

theorem measurable_compOn (A : Space d ≃ₗᵢ[ℝ] Space d) (U : Opens (Space d)) : Measurable (compDist (isoOn A U)) :=
  HigherDimLQGMetric.measurable_distOn_iff.2 fun _ => HigherDimLQGMetric.measurable_distOn_apply _

/-- `(g ∘ A)|_{A⁻¹U} = (g|_U) ∘ A`. -/
theorem restr_rot (A : Space d ≃ₗᵢ[ℝ] Space d) (U : Opens (Space d)) (g : Distribution d) : restr (preO A U) (rot A g) = compDist (isoOn A U) (restr U g) := by
  ext ψ
  change g _ = g _
  congr 1
  ext x
  refine (push_iso A _ x).trans ?_
  simp only [ContinuousLinearMap.coe_coe]
  rw [ST.coe_mono le_top, ST.coe_mono le_top, push_isoOn]

/-! ## Admissible fields -/

theorem isWholeSpaceLGF_rot (A : Space d ≃ₗᵢ[ℝ] Space d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Distribution d}
    (hh : HigherDimLQGMetric.IsWholeSpaceLGF h P) : HigherDimLQGMetric.IsWholeSpaceLGF (fun ω => rot A (h ω)) P := by
  have h0 : ∀ φ : Test d, ∫ x, (ST.isoDiffeo A).pushTest φ x = ∫ x, φ x := fun φ => by
    simp only [push_iso]; exact integral_iso A.symm fun x => φ x
  let T : HigherDimLQGMetric.TestRd0 d → HigherDimLQGMetric.TestRd0 d := fun φ => ⟨(ST.isoDiffeo A).pushTest φ.1, (h0 φ.1).trans φ.2⟩
  refine ⟨(measurable_rot A).comp hh.measurable, hh.gaussian.comp_right T, fun φ => hh.centered (T φ), fun φ ψ => (hh.covariance_eq (T φ) (T ψ)).trans ?_⟩
  unfold HigherDimLQGMetric.logCovRd
  rw [← integral_iso A]
  congr 1; funext x
  rw [← integral_iso A]
  congr 1; funext y
  change (ST.isoDiffeo A).pushTest φ.1 (A x) * _ * (ST.isoDiffeo A).pushTest ψ.1 (A y) = _
  rw [push_iso, push_iso, A.symm_apply_apply, A.symm_apply_apply, ← map_sub, A.norm_map]

theorem isLGFPlusCont_rot (A : Space d ≃ₗᵢ[ℝ] Space d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → Distribution d}
    (hg : HigherDimLQGMetric.IsLGFPlusCont g P) : HigherDimLQGMetric.IsLGFPlusCont (fun ω => rot A (g ω)) P := by
  obtain ⟨hm, f, hf, h⟩ := hg
  refine ⟨(measurable_rot A).comp hm, fun ω => (f ω).comp (cA A), (ContinuousMap.continuous_precomp (cA A)).measurable.comp hf, ?_⟩
  have e : (fun ω => rot A (g ω) - HigherDimLQGMetric.ofCont ((f ω).comp (cA A))) = fun ω => rot A (g ω - HigherDimLQGMetric.ofCont (f ω)) := by
    funext ω; rw [rot_sub, rot_ofCont]
  rw [e]
  exact isWholeSpaceLGF_rot A h

end AllChargeCovariance.Rot
