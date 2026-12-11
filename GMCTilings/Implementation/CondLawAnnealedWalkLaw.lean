import GMCTilings.Spec.Held

/-!
# Provider of the frozen theorem `cond_law_annealedWalkLaw`

Implementation module of the theorem anchor `GMCTilings/Frozen/CondLawAnnealedWalkLaw.lean` (packet GST-FROZEN). It declares
`GMCTilings.cond_law_annealedWalkLaw_impl` with the frozen statement verbatim (copied from `GMCTilings/Prototype/Statement.lean` by
`planning/tools/gen_frozen.py`), proved by `GMCTilings.cond_law_annealedWalkLaw_proof` (`GMCTilings.Spec.Held`, GST-SPEC (GST-W4, GST-W7)). It imports library modules only, never the anchor.
Sealing (orchestrator): the anchor's body becomes `by exact GMCTilings.cond_law_annealedWalkLaw_impl`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
variable {d : ℕ}

/-- D (GST-SA SA#06): the fidelity of the explicit kernels (T1 Lemma 1.S(b)), in integrated form, with no `condDistrib`. If the walk
`V` has conditional law `walkTrajLaw (nuclei N)` given `(h, N)`, then the field-conditional laws of the interpolated and step paths
are `annealedWalkLaw (ε⁻¹ M_h) t₀` and `annealedStepLaw (ε⁻¹ M_h) t₀`. -/
theorem cond_law_annealedWalkLaw_impl {γ : ℝ} (hγ : InRange d γ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistRd d} (H : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P)
    {ε : ℝ} (hε : 0 < ε) {N : Ω → Config (Euc d)} (hN : IsCoxGiven h N (poissonIntensity γ ε) P)
    {V : Ω → ℕ → Euc d} (hV : Measurable V)
    (hVlaw : ∀ (A : Set (DistRd d)) (B : Set (Config (Euc d))) (C : Set (ℕ → Euc d)),
      MeasurableSet A → MeasurableSet B → MeasurableSet C →
      P (h ⁻¹' A ∩ N ⁻¹' B ∩ V ⁻¹' C) = ∫⁻ ω in h ⁻¹' A ∩ N ⁻¹' B, walkTrajLaw (nuclei (N ω)) C ∂P)
    (t₀ : ℝ≥0) {A : Set (DistRd d)} (hA : MeasurableSet A) :
    (∀ E : Set (PathSpace d), MeasurableSet E → P (h ⁻¹' A ∩ (fun ω => interpPath t₀ (V ω)) ⁻¹' E) =
      ∫⁻ ω in h ⁻¹' A, annealedWalkLaw (poissonIntensity γ ε (h ω)) t₀ E ∂P) ∧
    (∀ E : Set (CadlagPath d), MeasurableSet E → P (h ⁻¹' A ∩ (fun ω => stepPath t₀ (V ω)) ⁻¹' E) =
      ∫⁻ ω in h ⁻¹' A, annealedStepLaw (poissonIntensity γ ε (h ω)) t₀ E ∂P) :=
  by apply GMCTilings.cond_law_annealedWalkLaw_proof <;> assumption

end GMCTilings
