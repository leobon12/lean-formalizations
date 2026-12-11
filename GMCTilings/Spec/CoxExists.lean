import GMCTilings.Spec.Transfer
import GMCTilings.Poisson.Kernel
import GMCTilings.Poisson.Rain

/-!
# Item 10 (`exists_isCoxGiven`) from the measurability of `gmc` (worker GST-SPEC)

Non-vacuity of the hypotheses of `Theorem11Statement`: GST-W2's cone on a `Type` space, with GST-W5's Poisson rain on
`ℝ^d × [0, ∞)` given the field (`Poisson.isCoxGiven_rain`); `pts ε` keeps the points of height at most `ε⁻¹`, for all `ε` at once.
The only input is the measurability of `f ↦ gmc γ f`, which is anchor E2 (`measurable_gmc_spec`; GST-W4's `measurable_gmc`, and the
field `GMCInput.measurable_gmc`). σ-finiteness of `gmc γ f` holds for every `f` (`Spec.sigmaFinite_gmc`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric

variable {d : ℕ}

/-- Item 10 (`exists_isCoxGiven`), given the measurability of `gmc` (anchor E2). -/
theorem Spec.exists_isCoxGiven_of_measurable_gmc (hgmc : ∀ β : ℝ, Measurable (gmc β : DistRd d → Measure (Euc d)))
    (hd : 3 ≤ d) {α κ γ : ℝ} (hκ : 0 < κ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (h : Ω → DistRd d)
      (pts : ℝ → Ω → Config (Euc d)), IsAlphaQuantumCone d α κ h P ∧
        ∀ ε, 0 < ε → IsCoxGiven h (pts ε) (poissonIntensity γ ε) P := by
  obtain ⟨Ω₀, m₀, P₀, hP₀, h₀, H₀⟩ := Cone.exists_isAlphaQuantumCone_final (α := α) hd hκ
  have hI : Measurable (gmc γ : DistRd d → Measure (Euc d)) := hgmc γ
  have hσ : ∀ f, SigmaFinite (gmc γ f : Measure (Euc d)) := Spec.sigmaFinite_gmc γ
  have hσ' : ∀ f, SigmaFinite (Poisson.rainIntensity (gmc γ f : Measure (Euc d))) := fun f =>
    have := hσ f
    Poisson.sigmaFinite_rainIntensity _
  let K : Kernel Ω₀ (Config (Euc d × ℝ)) :=
    (Poisson.pppKernel (Poisson.measurable_rainIntensity hI) hσ').comap h₀ H₀.measurable
  have hfst : MeasurePreserving Prod.fst (P₀ ⊗ₘ K) P₀ := ⟨measurable_fst, Measure.fst_compProd P₀ K⟩
  refine ⟨Ω₀ × Config (Euc d × ℝ), inferInstance, P₀ ⊗ₘ K, inferInstance, h₀ ∘ Prod.fst,
    fun ε ω => Poisson.rainSlice ε⁻¹ ω.2, Spec.IsAlphaQuantumCone.comp H₀ hfst, fun ε _ => ?_⟩
  exact Poisson.isCoxGiven_rain P₀ H₀.measurable hI hσ ε⁻¹

end GMCTilings
