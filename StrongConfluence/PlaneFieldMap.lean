import StrongConfluence.StatementAssignment
import AllChargeCovariance.StatementCheckField
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Fields under a linear isometry `A : E ≃ F`

`rot A g = g ∘ A ∈ 𝓓'(E)` for `g ∈ 𝓓'(F)`: `⟨g ∘ A, ψ⟩ = ⟨g, ψ ∘ A⁻¹⟩`. If `A` preserves the Lebesgue measure, the whole-space field, the pin, the sum with a function and `g(z + r·)` are carried along.
Model: `AllChargeCovariance/RotField.lean`, which treats `E = F = ℝ^d`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter
open AllChargeCovariance
open scoped Distributions ENNReal

namespace StrongConfluence.Plane

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Test functions -/

/-- `ψ ↦ ψ ∘ A⁻¹` from `𝓓_K` to `𝓓_{A(K)}`. -/
def pushK (A : E ≃ₗᵢ[ℝ] F) (K : Compacts E) : 𝓓^{⊤}_{K}(E, ℝ) →ₗ[ℝ] 𝓓^{⊤}_{K.map A A.continuous}(F, ℝ) where
  toFun f := ⟨fun y => f (A.symm y), f.contDiff.comp A.symm.contDiff, fun y hy => f.zero_on_compl fun h => hy ⟨_, h, A.apply_symm_apply y⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem continuous_pushK (A : E ≃ₗᵢ[ℝ] F) (K : Compacts E) : Continuous (pushK A K) := by
  refine (ContDiffMapSupportedIn.withSeminorms ℝ E ℝ ⊤ K).continuous_of_isBounded (ContDiffMapSupportedIn.withSeminorms ℝ F ℝ ⊤ _) _ (.of_real fun i => ⟨{i}, 1, fun f => ?_⟩)
  rw [Finset.sup_singleton, one_mul]
  refine ((pushK A K f).seminorm_le_iff ℝ (apply_nonneg _ _) i).2 fun _ x _ => ?_
  have h := A.symm.norm_iteratedFDeriv_comp_right (𝕜 := ℝ) (f : E → ℝ) x i
  exact (le_of_eq h).trans (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ)

theorem hasCompactSupport_push (A : E ≃ₗᵢ[ℝ] F) {f : E → ℝ} (hf : HasCompactSupport f) : HasCompactSupport fun y => f (A.symm y) :=
  hf.comp_homeomorph A.symm.toHomeomorph

/-- `ψ ↦ ψ ∘ A⁻¹`, `𝓓(E) → 𝓓(F)`. -/
def push (A : E ≃ₗᵢ[ℝ] F) : 𝓓((⊤ : Opens E), ℝ) →L[ℝ] 𝓓((⊤ : Opens F), ℝ) :=
  TestFunction.mkCLM ℝ (fun f => ⟨fun y : F => f (A.symm y), f.contDiff.comp A.symm.contDiff, hasCompactSupport_push A f.hasCompactSupport, subset_univ _⟩)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun K _ => (TestFunction.ofSupportedInCLM ℝ (n := ⊤) (Ω := (⊤ : Opens F)) (K := K.map A A.continuous) (subset_univ _)).continuous.comp (continuous_pushK A K))

theorem push_apply (A : E ≃ₗᵢ[ℝ] F) (ψ : 𝓓((⊤ : Opens E), ℝ)) (y : F) : push A ψ y = ψ (A.symm y) := rfl

theorem push_push_symm (A : E ≃ₗᵢ[ℝ] F) (ψ : 𝓓((⊤ : Opens F), ℝ)) : push A (push A.symm ψ) = ψ := by
  ext y; rw [push_apply, push_apply, A.symm_symm, A.apply_symm_apply]

/-! ## Distributions -/

section Dist
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- `g ∘ A`. -/
def rot (A : E ≃ₗᵢ[ℝ] F) (g : Dist F) : Dist E := g.comp (push A)

theorem rot_apply (A : E ≃ₗᵢ[ℝ] F) (g : Dist F) (ψ : 𝓓((⊤ : Opens E), ℝ)) : rot A g ψ = g (push A ψ) := rfl

theorem rot_rot_symm (A : E ≃ₗᵢ[ℝ] F) (g : Dist E) : rot A (rot A.symm g) = g := by
  ext ψ; rw [rot_apply, rot_apply]; exact congrArg g (push_push_symm A.symm ψ)

variable [MeasureSpace E] [BorelSpace E] [MeasureSpace F] [BorelSpace F]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem integral_iso [NormedSpace ℝ E] [NormedSpace ℝ F] {A : E ≃ₗᵢ[ℝ] F} (hA : MeasurePreserving A) (f : F → ℝ) : ∫ x, f (A x) = ∫ x, f x :=
  hA.integral_comp A.toHomeomorph.measurableEmbedding f

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem integral_push {A : E ≃ₗᵢ[ℝ] F} (hA : MeasurePreserving A) (ψ : 𝓓((⊤ : Opens E), ℝ)) : ∫ y, push A ψ y = ∫ x, ψ x := by
  rw [← integral_iso hA]; simp only [push_apply, A.symm_apply_apply]

/-- `(g + f) ∘ A = g ∘ A + f ∘ A`, `f` continuous. -/
theorem rot_addF [IsLocallyFiniteMeasure (volume : Measure E)] [IsLocallyFiniteMeasure (volume : Measure F)] {A : E ≃ₗᵢ[ℝ] F} (hA : MeasurePreserving A) (g : Dist F)
    {f : F → ℝ} (hf : Continuous f) : rot A (addF g f) = addF (rot A g) fun x => f (A x) := by
  ext ψ
  change g (push A ψ) + Distribution.ofFun ⊤ f volume ⊤ (push A ψ) = g (push A ψ) + Distribution.ofFun ⊤ (fun x => f (A x)) volume ⊤ ψ
  rw [Distribution.ofFun_apply (hf.locallyIntegrable.locallyIntegrableOn _), Distribution.ofFun_apply ((show Continuous fun x => f (A x) from hf.comp A.continuous).locallyIntegrable.locallyIntegrableOn _), ← integral_iso hA]
  simp only [push_apply, A.symm_apply_apply]

omit [MeasureSpace E] [BorelSpace E] in
/-- `|det D(φ⁻¹)| ψ ∘ φ⁻¹` for `φ(x) = r x + z`. -/
theorem pushTest_sim {r : ℝ} (hr : 0 < r) (z : E) (ψ : 𝓓((⊤ : Opens E), ℝ)) (y : E) :
    (ST.simDiffeo hr z).pushTest ψ y = r⁻¹ ^ Module.finrank ℝ E * ψ (r⁻¹ • (y + -z)) := by
  rw [ConformalDiffeo.pushTest_apply, ConformalDiffeo.pushFun_of_mem _ _ (mem_univ _)]
  have h1 : HasFDerivAt (fun y : E => r⁻¹ • (y + -z)) (r⁻¹ • ContinuousLinearMap.id ℝ E) y := ((hasFDerivAt_id y).add_const (-z)).const_smul r⁻¹
  change |(fderiv ℝ (fun y : E => r⁻¹ • (y + -z)) y).det| * ψ (r⁻¹ • (y + -z)) = _
  rw [h1.fderiv]
  have h2 : (r⁻¹ • ContinuousLinearMap.id ℝ E).det = r⁻¹ ^ Module.finrank ℝ E :=
    (LinearMap.det_smul r⁻¹ (LinearMap.id : E →ₗ[ℝ] E)).trans (by rw [LinearMap.det_id, mul_one])
  rw [h2, abs_of_pos (by positivity)]

omit [MeasureSpace E] [BorelSpace E] [MeasureSpace F] [BorelSpace F] in
/-- `g(Az + r·) ∘ A = (g ∘ A)(z + r·)`. -/
theorem rot_similar (A : E ≃ₗᵢ[ℝ] F) {r : ℝ} (hr : 0 < r) (z : E) (g : Dist F) : rot A (similar hr (A z) g) = similar hr z (rot A g) := by
  ext ψ
  change g ((ST.simDiffeo hr (A z)).pushTest (push A ψ)) = g (push A ((ST.simDiffeo hr z).pushTest ψ))
  congr 1
  ext y
  rw [push_apply, pushTest_sim, pushTest_sim, push_apply, A.toLinearEquiv.finrank_eq]
  simp [map_add]

/-! ## The field and the pin -/

/-- The whole-space field is carried to the whole-space field. -/
theorem isWholeSpaceField_rot {A : E ≃ₗᵢ[ℝ] F} (hA : MeasurePreserving A) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Dist F}
    (hh : IsWholeSpaceField h P) : IsWholeSpaceField (fun ω => rot A (h ω)) P := by
  let T : {ψ : 𝓓((⊤ : Opens E), ℝ) // ∫ z, ψ z = 0} → {ψ : 𝓓((⊤ : Opens F), ℝ) // ∫ z, ψ z = 0} := fun ψ => ⟨push A ψ.1, (integral_push hA ψ.1).trans ψ.2⟩
  refine ⟨ST.measurable_cylinder_iff.2 fun ψ => ST.measurable_cylinder_iff.1 hh.measurable (push A ψ), hh.gaussian.comp_right T, fun ψ => hh.centered (T ψ),
    fun ψ χ => (hh.covariance_eq (T ψ) (T χ)).trans ?_⟩
  rw [← integral_iso hA]
  congr 1; funext x
  rw [← integral_iso hA]
  congr 1; funext y
  change ψ.1 (A.symm (A x)) * (-Real.log ‖A x - A y‖) * χ.1 (A.symm (A y)) = _
  rw [A.symm_apply_apply, A.symm_apply_apply, ← map_sub, A.norm_map]

/-- The pin `ρ ∘ A⁻¹`. -/
def pushPin {A : E ≃ₗᵢ[ℝ] F} (hA : MeasurePreserving A) (ρ : PinDensity E) : PinDensity F := ⟨push A ρ.toFun, fun y => ρ.nonneg (A.symm y), (integral_push hA _).trans ρ.mass⟩

/-- If `h` is pinned by `ρ ∘ A⁻¹`, then `h ∘ A` is pinned by `ρ`. -/
theorem isPinnedField_rot {A : E ≃ₗᵢ[ℝ] F} (hA : MeasurePreserving A) (ρ : PinDensity E) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Dist F}
    (hh : IsPinnedField (pushPin hA ρ) h P) : IsPinnedField ρ (fun ω => rot A (h ω)) P := ⟨isWholeSpaceField_rot hA hh.field, hh.pinned⟩

end Dist
end StrongConfluence.Plane
