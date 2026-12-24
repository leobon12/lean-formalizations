import StrongConfluence.PlaneTransport
import AllChargeCovariance.PlaneConjStrong
import AllChargeCovariance.StatementCheckForms

/-!
# Definition 1.1 in the plane, part 1: fields under linear isometries

`Plane.rot A g = g ∘ A` for a linear isometry `A : E ≃ F` (`StrongConfluence.PlaneFieldMap`). Here:
* `rot_trans`; `isAdmissible_rot`: admissible fields are carried to admissible fields;
* `rot_rotation`, `rot_conj`: for `E = F = ℂ` it is `GaussianLQG.rotDist a`, resp. `conjDist`, the maps of the planar library;
* `rotOn A U k`: the composition of `k ∈ 𝓓'(U)` with `A : A⁻¹U → U`; `restr_rot`: `(g ∘ A)|_{A⁻¹U} = (g|_U) ∘ A`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter
open AllChargeCovariance StrongConfluence StrongConfluence.Plane
open scoped Distributions ENNReal

namespace ChargeContinuity.CanPl

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `𝓓'(E)`. -/
abbrev Dst (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] : Type _ := StrongConfluence.Dist E

section Alg
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

/-- `(g ∘ B) ∘ A = g ∘ (B ∘ A)`. -/
theorem rot_trans (A : E ≃ₗᵢ[ℝ] F) (B : F ≃ₗᵢ[ℝ] G) (g : Dst G) : rot A (rot B g) = rot (A.trans B) g := rfl

theorem rot_sub (A : E ≃ₗᵢ[ℝ] F) (g k : Dst F) : rot A (g - k) = rot A g - rot A k := rfl

theorem measurable_rot (A : E ≃ₗᵢ[ℝ] F) : Measurable[cylinder ⊤, cylinder ⊤] (rot A) := by
  let _ : MeasurableSpace (Dst F) := cylinder ⊤
  exact ST.measurable_cylinder_iff.2 fun ψ => ST.measurable_cylinder_iff.1 (measurable_id (α := Dst F)) (push A ψ)

variable [MeasureSpace E] [BorelSpace E] [MeasureSpace F] [BorelSpace F]

theorem rot_ofFun [IsLocallyFiniteMeasure (volume : Measure E)] [IsLocallyFiniteMeasure (volume : Measure F)] {A : E ≃ₗᵢ[ℝ] F} (hA : MeasurePreserving A)
    {f : F → ℝ} (hf : Continuous f) : rot A (Distribution.ofFun ⊤ f volume ⊤) = Distribution.ofFun ⊤ (fun x => f (A x)) volume ⊤ := by
  have h := rot_addF hA 0 hf
  simp only [addF, zero_add] at h
  exact h.trans (zero_add _)

/-- **Admissible fields are carried to admissible fields.** -/
theorem isAdmissible_rot [IsLocallyFiniteMeasure (volume : Measure E)] [IsLocallyFiniteMeasure (volume : Measure F)] {A : E ≃ₗᵢ[ℝ] F} (hA : MeasurePreserving A)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → Dst F} (hg : IsAdmissible g P) : IsAdmissible (fun ω => rot A (g ω)) P := by
  obtain ⟨hm, f, hf, H⟩ := hg
  let cA : C(E, F) := ⟨A, A.continuous⟩
  refine ⟨(measurable_rot A).comp hm, fun ω => (f ω).comp cA, (ContinuousMap.continuous_precomp cA).measurable.comp hf, ?_⟩
  have e : (fun ω => rot A (g ω) - Distribution.ofFun ⊤ ((f ω).comp cA) volume ⊤) = fun ω => rot A (g ω - Distribution.ofFun ⊤ (f ω) volume ⊤) := by
    funext ω
    rw [rot_sub, rot_ofFun hA (f ω).continuous]; rfl
  rw [e]; exact isWholeSpaceField_rot hA H

end Alg

/-! ## The isometries of `ℂ` -/

theorem rot_rotation (a : Circle) (g : Dst ℂ) : rot (rotation a) g = GaussianLQG.rotDist a g := by
  ext ψ
  rw [rot_apply, GaussianLQG.rotDist_apply]
  congr 1; ext x
  rw [GaussianLQG.testRot_apply a.coe_ne_zero, push_apply, rotation_symm, rotation_apply, Circle.coe_inv]

theorem rot_conj (g : Dst ℂ) : rot Complex.conjLIE g = AllChargeCovariance.Plane.conjDist g := by
  ext ψ
  rw [rot_apply, AllChargeCovariance.Plane.conjDist_apply]
  congr 1

/-! ## Open sets -/

/-- `A⁻¹(U)`. -/
def preO (A : E ≃ₗᵢ[ℝ] F) (U : Opens F) : Opens E := ⟨A ⁻¹' (U : Set F), U.isOpen.preimage A.continuous⟩

theorem mem_preO {A : E ≃ₗᵢ[ℝ] F} {U : Opens F} {x : E} : x ∈ preO A U ↔ A x ∈ U := Iff.rfl

theorem symm_mem_preO {A : E ≃ₗᵢ[ℝ] F} {U : Opens F} {y : F} : A.symm y ∈ preO A U ↔ y ∈ U := by rw [mem_preO, A.apply_symm_apply]

theorem coe_preO (A : E ≃ₗᵢ[ℝ] F) (U : Opens F) : (preO A U : Set E) = A.symm '' (U : Set F) := by
  ext x
  exact ⟨fun hx => ⟨A x, hx, A.symm_apply_apply x⟩, by rintro ⟨y, hy, rfl⟩; exact symm_mem_preO.2 hy⟩

theorem isConnected_preO (A : E ≃ₗᵢ[ℝ] F) {U : Opens F} (hU : IsConnected (U : Set F)) : IsConnected (preO A U : Set E) := by
  rw [coe_preO]; exact hU.image _ A.symm.continuous.continuousOn

theorem tsupport_pushOn (A : E ≃ₗᵢ[ℝ] F) {U : Opens F} (f : 𝓓(preO A U, ℝ)) : tsupport (fun y => f (A.symm y)) ⊆ (U : Set F) := fun y hy => by
  have h1 : A.symm y ∈ preO A U := f.tsupport_subset (tsupport_comp_subset_preimage f A.symm.continuous hy)
  exact symm_mem_preO.1 h1

/-- `ψ ↦ ψ ∘ A⁻¹`, `𝓓(A⁻¹U) → 𝓓(U)`. -/
def pushOn (A : E ≃ₗᵢ[ℝ] F) (U : Opens F) : 𝓓(preO A U, ℝ) →L[ℝ] 𝓓(U, ℝ) :=
  TestFunction.mkCLM ℝ (fun f => ⟨fun y : F => f (A.symm y), f.contDiff.comp A.symm.contDiff, hasCompactSupport_push A f.hasCompactSupport, tsupport_pushOn A f⟩)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun K hK => by
      have hs : (K.map A A.continuous : Set F) ⊆ U := by rintro _ ⟨x, hx, rfl⟩; exact hK hx
      exact (TestFunction.ofSupportedInCLM ℝ (n := ⊤) (Ω := U) (K := K.map A A.continuous) hs).continuous.comp (continuous_pushK A K))

theorem pushOn_apply (A : E ≃ₗᵢ[ℝ] F) (U : Opens F) (ψ : 𝓓(preO A U, ℝ)) (y : F) : pushOn A U ψ y = ψ (A.symm y) := rfl

/-- `k ∘ A ∈ 𝓓'(A⁻¹U)` for `k ∈ 𝓓'(U)`. -/
def rotOn (A : E ≃ₗᵢ[ℝ] F) (U : Opens F) (k : 𝓓'(U, ℝ)) : 𝓓'(preO A U, ℝ) := k.comp (pushOn A U)

theorem measurable_rotOn (A : E ≃ₗᵢ[ℝ] F) (U : Opens F) : Measurable[cylinder U, cylinder (preO A U)] (rotOn A U) := by
  let _ : MeasurableSpace 𝓓'(U, ℝ) := cylinder U
  exact ST.measurable_cylinder_iff.2 fun ψ => ST.measurable_cylinder_iff.1 (measurable_id (α := 𝓓'(U, ℝ))) (pushOn A U ψ)

/-- `(g ∘ A)|_{A⁻¹U} = (g|_U) ∘ A`. -/
theorem restr_rot [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (A : E ≃ₗᵢ[ℝ] F) (U : Opens F) (g : Dst F) : restr (preO A U) (rot A g) = rotOn A U (restr U g) := by
  ext ψ
  change g (push A _) = g _
  congr 1; ext y
  rw [push_apply]
  exact (congrFun (ST.coe_mono le_top ψ) (A.symm y)).trans (congrFun (ST.coe_mono le_top (pushOn A U ψ)) y).symm

end ChargeContinuity.CanPl
