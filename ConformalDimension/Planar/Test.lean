import Mathlib.Analysis.Distribution.TestFunction

/-!
# Pullback of test functions along a continuous linear equivalence (packet PD4, blueprint D §3.4 item 1)

For a continuous linear equivalence `e : E ≃L[ℝ] F` of real normed spaces and open sets `Ω ⊆ F`, `Ω' ⊆ E` with
`e⁻¹ Ω ⊆ Ω'`, `testComp e hΩ : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω', ℝ)` is the pullback `φ ↦ φ ∘ e`.

* smoothness: `φ ∘ e` is smooth (`ContDiff.comp` with the linear map `e`);
* support: `tsupport (φ ∘ e) = e⁻¹ (tsupport φ)` is compact (`e` is a homeomorphism) and lies in `e⁻¹ Ω ⊆ Ω'`;
* continuity: by the universal property of the topology of `𝓓(Ω)` (`TestFunction.mkCLM`) it suffices that for each
  compact `K ⊆ Ω` the map `𝓓_K(F) → 𝓓(Ω')` is continuous; it factors through `𝓓_{e⁻¹K}(E)`, and
  `𝓓_K(F) → 𝓓_{e⁻¹K}(E)` is continuous because its `i`-th structure map is
  `x ↦ (D^i φ)(e x) ∘ (e, …, e)` (`ContinuousLinearMap.iteratedFDeriv_comp_right`), a continuous function of `D^i φ`.

This is the template of LQGMetric's `testAffinePull` (`LQGMetric/Statement/Field.lean`), with a general linear
equivalence in place of the affine map of `ℂ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set TopologicalSpace
open scoped Distributions

namespace ConformalDimension.Planar

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The compact `e⁻¹ K = e.symm '' K`. -/
def compactsPull (e : E ≃L[ℝ] F) (K : Compacts F) : Compacts E :=
  K.map e.symm e.symm.continuous

theorem mem_compactsPull_of (e : E ≃L[ℝ] F) (K : Compacts F) {x : E} (hx : e x ∈ (K : Set F)) :
    x ∈ (compactsPull e K : Set E) :=
  ⟨e x, hx, e.symm_apply_apply x⟩

/-- `φ ↦ φ ∘ e` from `𝓓_K(F)` to `𝓓_{e⁻¹ K}(E)`. -/
def pullK (e : E ≃L[ℝ] F) (K : Compacts F) :
    𝓓^{⊤}_{K}(F, ℝ) →ₗ[ℝ] 𝓓^{⊤}_{compactsPull e K}(E, ℝ) where
  toFun φ :=
    { toFun := φ ∘ e
      contDiff' := φ.contDiff.comp e.contDiff
      zero_on_compl' := fun _ hx => φ.zero_on_compl (fun hK => hx (mem_compactsPull_of e K hK)) }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem continuous_pullK (e : E ≃L[ℝ] F) (K : Compacts F) : Continuous (pullK e K) := by
  rw [ContDiffMapSupportedIn.continuous_iff_comp]
  intro i
  let Ψ := (ContinuousMultilinearMap.compContinuousLinearMapL (𝕜 := ℝ)
      (E := fun _ : Fin i => E) (E₁ := fun _ : Fin i => F) (F := ℝ)
      (fun _ => (e : E →L[ℝ] F))).compLeftContinuousBounded F
  have key : (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i ∘ pullK e K) =
      (fun g => (Ψ g).compContinuous ⟨e, e.continuous⟩) ∘
        ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i := by
    funext φ
    ext x : 1
    simp only [Function.comp_apply, ContDiffMapSupportedIn.structureMapCLM_top_apply]
    rw [BoundedContinuousFunction.compContinuous_apply,
      ContinuousLinearMap.compLeftContinuousBounded_apply,
      ContDiffMapSupportedIn.structureMapCLM_top_apply]
    exact (e : E →L[ℝ] F).iteratedFDeriv_comp_right φ.contDiff x (by exact_mod_cast le_top)
  rw [key]
  exact ((BoundedContinuousFunction.continuous_compContinuous _).comp Ψ.continuous).comp
    (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i).continuous

/-- The underlying map of `testComp`: `φ ↦ φ ∘ e`. -/
def testCompFun (e : E ≃L[ℝ] F) {Ω : Opens F} {Ω' : Opens E} (hΩ : e ⁻¹' (Ω : Set F) ⊆ Ω')
    (φ : 𝓓(Ω, ℝ)) : 𝓓(Ω', ℝ) :=
  ⟨φ ∘ e, φ.contDiff.comp e.contDiff, φ.hasCompactSupport.comp_homeomorph e.toHomeomorph,
    ((tsupport_comp_eq_preimage φ e.toHomeomorph).le.trans (preimage_mono φ.tsupport_subset)).trans hΩ⟩

/-- **Pullback of test functions** along `e`: `φ ↦ φ ∘ e`, `𝓓(Ω) → 𝓓(Ω')` for `e⁻¹ Ω ⊆ Ω'`. -/
def testComp (e : E ≃L[ℝ] F) {Ω : Opens F} {Ω' : Opens E} (hΩ : e ⁻¹' (Ω : Set F) ⊆ Ω') :
    𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω', ℝ) :=
  TestFunction.mkCLM ℝ (testCompFun e hΩ) (fun _ _ => rfl) (fun _ _ => rfl) (fun K hK => by
    have hK' : ((compactsPull e K : Compacts E) : Set E) ⊆ Ω' := by
      rintro _ ⟨y, hy, rfl⟩
      apply hΩ
      show e (e.symm y) ∈ (Ω : Set F)
      rw [e.apply_symm_apply]
      exact hK hy
    have : testCompFun e hΩ ∘ TestFunction.ofSupportedIn hK =
        TestFunction.ofSupportedInCLM ℝ hK' ∘ pullK e K := by
      funext φ
      ext x
      rfl
    rw [this]
    exact (TestFunction.ofSupportedInCLM ℝ hK').continuous.comp (continuous_pullK e K))

@[simp]
theorem testComp_apply (e : E ≃L[ℝ] F) {Ω : Opens F} {Ω' : Opens E} (hΩ : e ⁻¹' (Ω : Set F) ⊆ Ω')
    (φ : 𝓓(Ω, ℝ)) (x : E) : testComp e hΩ φ x = φ (e x) :=
  rfl

theorem coe_testComp (e : E ≃L[ℝ] F) {Ω : Opens F} {Ω' : Opens E} (hΩ : e ⁻¹' (Ω : Set F) ⊆ Ω')
    (φ : 𝓓(Ω, ℝ)) : ⇑(testComp e hΩ φ) = ⇑φ ∘ ⇑e :=
  rfl

end ConformalDimension.Planar
