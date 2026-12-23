import NonposCharge.Defs.S02

/-!
# Pullback of distributions by an orthogonal map

`testOrth O` is a continuous linear map on test functions, so `h ↦ h(O ·)` maps distributions to distributions.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open scoped Distributions

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- `φ ↦ φ ∘ O⁻¹` as a continuous linear map. -/
def testOrthCLM (O : Space d ≃ₗᵢ[ℝ] Space d) : Test d →L[ℝ] Test d :=
  TestFunction.mkCLM ℝ (testOrth O) (fun _ _ => rfl) (fun _ _ => rfl) (fun K _ => by
    let L : Space d →L[ℝ] Space d := O.symm.toContinuousLinearEquiv.toContinuousLinearMap
    let K' : Compacts (Space d) := K.map O O.continuous
    have hmem : ∀ x, O.symm x ∈ (K : Set (Space d)) → x ∈ (K' : Set (Space d)) :=
      fun x hx => ⟨O.symm x, hx, O.apply_symm_apply x⟩
    let pull : 𝓓^{⊤}_{K}(Space d, ℝ) →ₗ[ℝ] 𝓓^{⊤}_{K'}(Space d, ℝ) :=
      { toFun := fun φ =>
          { toFun := fun x => φ (O.symm x)
            contDiff' := φ.contDiff.comp O.symm.contDiff
            zero_on_compl' := fun x hx => φ.zero_on_compl (fun hK => hx (hmem x hK)) }
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hpull : Continuous pull := by
      rw [ContDiffMapSupportedIn.continuous_iff_comp]
      intro i
      let Ψ := (ContinuousMultilinearMap.compContinuousLinearMapL (𝕜 := ℝ)
          (E := fun _ : Fin i => Space d) (E₁ := fun _ : Fin i => Space d) (F := ℝ)
          (fun _ => L)).compLeftContinuousBounded (Space d)
      have key : (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i ∘ pull) =
          (fun g => (Ψ g).compContinuous ⟨fun x : Space d => O.symm x, O.symm.continuous⟩) ∘
            ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i := by
        funext φ
        ext x : 1
        simp only [Function.comp_apply, ContDiffMapSupportedIn.structureMapCLM_top_apply]
        rw [BoundedContinuousFunction.compContinuous_apply,
          ContinuousLinearMap.compLeftContinuousBounded_apply,
          ContDiffMapSupportedIn.structureMapCLM_top_apply]
        exact L.iteratedFDeriv_comp_right φ.contDiff x (by exact_mod_cast le_top)
      rw [key]
      exact ((BoundedContinuousFunction.continuous_compContinuous _).comp Ψ.continuous).comp
        (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i).continuous
    refine Continuous.congr
      ((TestFunction.ofSupportedInCLM ℝ (subset_univ (K' : Set (Space d)))).continuous.comp hpull)
      (fun φ => ?_)
    ext x
    rfl)

theorem testOrthCLM_apply (O : Space d ≃ₗᵢ[ℝ] Space d) (φ : Test d) : testOrthCLM O φ = testOrth O φ := rfl

/-- The distribution `h(O ·)`. -/
def distOrth (O : Space d ≃ₗᵢ[ℝ] Space d) (h : Distribution d) : Distribution d := h.comp (testOrthCLM O)

theorem distOrth_apply (O : Space d ≃ₗᵢ[ℝ] Space d) (h : Distribution d) (φ : Test d) :
    distOrth O h φ = h (testOrth O φ) := rfl

/-- Two random distributions whose pairing with each test function agrees a.s. are a.s. equal. -/
theorem ae_eq_distribution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F G : Ω → Distribution d}
    (h : ∀ φ : Test d, (fun ω => F ω φ) =ᵐ[P] fun ω => G ω φ) : F =ᵐ[P] G := by
  filter_upwards [ae_all_iff.2 fun j : ℕ × ℕ => h (distGen ⊤ j)] with ω hω
  exact injective_distOn_pairings ⊤ (funext hω)

end NonposCharge.Proofs
