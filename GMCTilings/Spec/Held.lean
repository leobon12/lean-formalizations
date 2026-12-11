import GMCTilings.Spec.Anchors
import GMCTilings.Spec.CoxExists
import GMCTilings.Spec.GoodNuclei
import GMCTilings.Spec.CondLaw
import GMCTilings.Spec.Theorem
import GMCTilings.GMC.Det
import GMCTilings.GMC.Vague
import GMCTilings.GMC.ConeInputs

/-!
# Specification anchors proved from GST-W4's modules, not yet committed (worker GST-SPEC) — HELD

**This module imports modules of a running worker that are not committed:** `GMC/Det`, `GMC/Vague`, `GMC/ConeInputs` (GST-W4, block D;
with GST-W1's `Field/Split`). It is not in the root `GMCTilings.lean` until they land; it compiled against them as they stood at
2026-11-09 16:5x (all targets up to date). The anchors that use GST-W9's `Clock/` are in `Spec/HeldClock.lean`.

Anchors here:
* E2 `measurable_gmc_spec`: GST-W4's `measurable_gmc` (`GMC/Vague.lean`), the same statement.
* 12 `gmc_coneMove`: GST-W4's `isGMCLimit_coneMove` (`GMC/Det.lean`), the same statement.
* 11 `ae_isGMCLimit_cone`: GST-W4's `ae_mem_gmcGood_gamma_alpha` (`GMC/ConeInputs.lean`, stated for `Ω : Type*`) with `gmc_isGMCLimit`.
* 10 `exists_isCoxGiven`, A `ae_good_nuclei`, D `cond_law_annealedWalkLaw`: the reductions of `Spec/CoxExists`, `Spec/GoodNuclei`,
  `Spec/CondLaw`, with GST-W4's `gmcInput`, `massBoundsInput`.
* Item 1 `theorem11`, modulo `ClockInput`, `ClockLawInput`, `NormalizerInput` only.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric

variable {d : ℕ}

/-! ### Block D (GST-W4): items 10, 11, 12, E2, A, D -/

open HigherDimLFPP (Rd) in
/-- E2 (`measurable_gmc_spec`). Provider: GST-W4's `measurable_gmc` (`GMC/Vague.lean`). -/
theorem measurable_gmc_spec_proof (β : ℝ) : Measurable (gmc β : DistRd d → Measure (Rd d)) :=
  measurable_gmc β

/-- Item 12 (`gmc_coneMove`). Provider: GST-W4's `isGMCLimit_coneMove` (`GMC/Det.lean`). -/
theorem gmc_coneMove_proof {β Q : ℝ} (z : Euc d) {r : ℝ} (hr : 0 < r) (b : ℝ) (h : DistRd d)
    (hh : ∃ μ, IsGMCLimit β h μ) :
    IsGMCLimit β (coneMove Q z r b h)
      ((ENNReal.ofReal (Real.exp (β * b) * r ^ (β * Q - β ^ 2 / 2 - d))) •
        (gmc β h).map (fun x => r⁻¹ • (x - z))) :=
  isGMCLimit_coneMove z hr b h hh

/-- Item 11 (`ae_isGMCLimit_cone`). Provider: GST-W4's `ae_mem_gmcGood_gamma_alpha` (`GMC/ConeInputs.lean`), for every `Ω : Type*`. -/
theorem ae_isGMCLimit_cone_proof {d : ℕ} {γ : ℝ} (hγ : InRange d γ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistRd d} (H : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) :
    ∀ᵐ ω ∂P, IsGMCLimit γ (h ω) (gmc γ (h ω)) ∧ IsGMCLimit (alpha d γ) (h ω) (gmc (alpha d γ) (h ω)) := by
  filter_upwards [ae_mem_gmcGood_gamma_alpha hγ H] with ω hω
  exact ⟨gmc_isGMCLimit hω.1.1, gmc_isGMCLimit hω.2.1⟩

/-- Item 10 (`exists_isCoxGiven`). `Spec.exists_isCoxGiven_of_measurable_gmc` with GST-W4's `measurable_gmc`. -/
theorem exists_isCoxGiven_proof (hd : 3 ≤ d) {α κ γ : ℝ} (hκ : 0 < κ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (h : Ω → DistRd d)
      (pts : ℝ → Ω → Config (Euc d)), IsAlphaQuantumCone d α κ h P ∧
        ∀ ε, 0 < ε → IsCoxGiven h (pts ε) (poissonIntensity γ ε) P :=
  Spec.exists_isCoxGiven_of_measurable_gmc (fun β => measurable_gmc β) hd hκ

/-- Anchor A (`ae_good_nuclei`). `Spec.ae_good_nuclei_of_inputs` with GST-W4's `gmcInput`, `massBoundsInput`. -/
theorem ae_good_nuclei_proof {γ : ℝ} (hγ : InRange d γ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistRd d} (H : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P)
    {ε : ℝ} (hε : 0 < ε) {N : Ω → Config (Euc d)} (hN : IsCoxGiven h N (poissonIntensity γ ε) P) :
    ∀ᵐ ω ∂P, (nuclei (N ω)).Countable ∧ (nuclei (N ω)).Nonempty ∧
      (∀ R : ℝ, (nuclei (N ω) ∩ Metric.ball 0 R).Finite) ∧
      (∀ v ∈ nuclei (N ω), Bornology.IsBounded (voronoiCell (nuclei (N ω)) v)) ∧
      (∀ v ∈ nuclei (N ω), voronoiPi (nuclei (N ω)) v ≠ 0 ∧ voronoiPi (nuclei (N ω)) v ≠ ⊤) ∧
      (∃! o, o ∈ nuclei (N ω) ∧ (0 : Euc d) ∈ voronoiCell (nuclei (N ω)) o) ∧
      IsWalkLaw (nuclei (N ω)) (rootNucleus (nuclei (N ω))) (walkTrajLaw (nuclei (N ω))) ∧
      rootRatio (gmc (alpha d γ) (h ω)) (nuclei (N ω)) ≠ 0 ∧
      rootRatio (gmc (alpha d γ) (h ω)) (nuclei (N ω)) ≠ ⊤ :=
  Spec.ae_good_nuclei_of_inputs gmcInput massBoundsInput hγ H hε hN

/-- Anchor D (`cond_law_annealedWalkLaw`). `Spec.cond_law_annealedWalkLaw_of_inputs` with GST-W4's `gmcInput`, `massBoundsInput`. -/
theorem cond_law_annealedWalkLaw_proof {γ : ℝ} (hγ : InRange d γ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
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
  Spec.cond_law_annealedWalkLaw_of_inputs gmcInput massBoundsInput hγ H hε hN hV hVlaw t₀ hA

/-! ### Item 1 -/

/-- Item 1 (`theorem11`), modulo `ClockInput` (block E), `ClockLawInput` (block I) and `NormalizerInput` (block H). -/
theorem Spec.theorem11_of_remaining_inputs (hc : ClockInput) (hl : ClockLawInput) (hn : NormalizerInput) :
    Theorem11Statement :=
  Spec.theorem11_of_open_inputs gmcInput massBoundsInput hc hl hn

end GMCTilings
