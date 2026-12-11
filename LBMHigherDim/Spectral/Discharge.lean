import LBMHigherDim.Spectral.Main
import LBMHigherDim.GMC.Moments.ScaleBound
import LBMHigherDim.GMC.L1Phase.IsGMCOf
import LBMHigherDim.TimeChange.Spectral.Main
import LBMHigherDim.LBM.Increase

/-!
# Discharging `SpecPrereqs` and the `L¹`-phase input from the landed blocks

* `canonL1_of_subcritical`: GMC1's `canonL1PhaseInput` (every `α² < 2d`);
* `specPrereqs`: `SpecPrereqs d` from LBM-MOM2's `ae_canonGMC_ball_le_scale` (Lemma A.4), LBM-ASM's `ae_strictMono_pcafClock`
  ((B3) for `µ_h`) and LBM-L2A's `hasHeatKernel_lbmLawFrom'` (Proposition 2.5);
* hence `ae_specGMC_lbm'`, `theoremB_structural'` with no named input, and `theoremB_kernel_of'` from Lemma L3.8 alone.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric

variable {d : ℕ}

theorem sq_lt_of_lt_sqrt {α : ℝ} (hα : 0 < α) (hα' : α < Real.sqrt (2 * d)) : α ^ 2 < 2 * d :=
  (Real.lt_sqrt hα.le).1 hα'

/-- GMC1's `L¹`-phase input, for every subcritical parameter. -/
theorem canonL1_of_subcritical {γ : ℝ} (hγ : Subcritical d γ) :
    (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ) := fun _ =>
  canonL1PhaseInput hγ.two_le hγ.alpha_pos (sq_lt_of_lt_sqrt hγ.alpha_pos (alpha_lt_sqrt hγ))

/-- **`SpecPrereqs d` holds** (all three components are landed results). -/
theorem specPrereqs (hd : 2 ≤ d) : SpecPrereqs d := by
  refine ⟨fun α hα hα' => ?_, fun γ hγ => ?_, fun ν hν => Spectral.hasHeatKernel_lbmLawFrom' hd hν⟩
  · have hP := (normLGFLaw_spec d hd).1
    have hL1 : (d : ℝ) ≤ α ^ 2 → CanonL1PhaseInput.{0} d α := fun _ =>
      canonL1PhaseInput hd hα (sq_lt_of_lt_sqrt hα hα')
    exact ae_canonGMC_ball_le_scale hd hL1 hα hα' (normLGFLaw_spec d hd).2.1
  · exact ae_strictMono_pcafClock hγ (momFieldFacts hd) (canonL1_of_subcritical hγ)

/-- **Proposition L3.6** for `µ̄`, on the canonical field, with no named input. -/
theorem ae_specGMC_lbm' {γ : ℝ} (hγ : Subcritical d γ) {β : ℝ} (hβ : β < GMCTilings.coupling d γ) :
    ∀ᵐ g ∂(normLGFLaw d), IsKatoPB (specGMC d γ β g) ∧
      (IsStrictPCAF (pcafClock (specGMC d γ β g)) ∧ HasRevuzFormula (pcafClock (specGMC d γ β g)) (specGMC d γ β g) ∧
        HasGreenMartingale (pcafClock (specGMC d γ β g)) (specGMC d γ β g)) ∧
      (∀ x : Euc d, ∀ᵐ b ∂(bm x), StrictMono (pcafClock (specGMC d γ β g) b) ∧
        Tendsto (pcafClock (specGMC d γ β g) b) atTop (𝓝 ⊤)) ∧
      ∀ (x : Euc d) (ψ : ℝ → ℝ≥0∞) (f : Euc d → ℝ≥0∞), Measurable ψ → Measurable f →
        (∀ᵐ b ∂(bm x), (GMCTilings.lbmPath (specGMC d γ β g) b).path 0 = x) ∧
        ∫⁻ b, (∫⁻ t in Ioi (0 : ℝ), ψ t * f ((GMCTilings.lbmPath (specGMC d γ β g) b).path t.toNNReal)) ∂(bm x) =
          ∫⁻ b, ∫⁻ s, ψ (pcafClock (specGMC d γ β g) b s.toNNReal).toReal * f (b s.toNNReal)
            ∂clockMeasure (pcafClock (specGMC d γ β g) b) ∂(bm x) :=
  ae_specGMC_lbm hγ (canonL1_of_subcritical hγ) (specPrereqs hγ.two_le) hβ

/-- **Theorem B, first clause** (prototype `theoremB`), for every normalized LGF, with no named input. -/
theorem theoremB_structural' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} {γ : ℝ} (hγ : Subcritical d γ) {β : ℝ} (hβ : β < GMCTilings.coupling d γ)
    (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, IsKatoPB (specGMC d γ β (h ω)) ∧ ∀ x, ∀ᵐ b ∂(bm x), StrictMono (pcafClock (specGMC d γ β (h ω)) b) ∧
      Tendsto (pcafClock (specGMC d γ β (h ω)) b) atTop (𝓝 ⊤) :=
  theoremB_structural hγ (canonL1_of_subcritical hγ) (specPrereqs hγ.two_le) hβ hh

/-- **The prototype `theoremB_kernel`**, its conclusion verbatim, from Lemma L3.8 (`PastRevuzInput d`) alone. -/
theorem theoremB_kernel_of' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} {γ : ℝ} (hγ : Subcritical d γ) (hPR : PastRevuzInput d) {β : ℝ}
    (hβ : β < GMCTilings.coupling d γ) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P,
      ((∀ x, AEMeasurable (GMCTilings.lbmPath (specGMC d γ β (h ω))) (bm x)) ∧
        HasHeatKernel (lbmLawFrom (specGMC d γ β (h ω))) (specGMC d γ β (h ω))) ∧
      (∀ (x : Euc d) (ψ : ℝ → ℝ≥0∞) (f : Euc d → ℝ≥0∞), Measurable ψ → Measurable f →
        Measurable (Function.uncurry (psiKernel (specGMC d γ β (h ω)) ψ)) ∧
        ∫⁻ t in Set.Ioi (0 : ℝ), ψ t * lbmSemigroup (specGMC d γ β (h ω)) t.toNNReal f x =
          ∫⁻ y, f y * psiKernel (specGMC d γ β (h ω)) ψ x y ∂(specGMC d γ β (h ω))) ∧
      ∀ p : ℝ × Euc d × Euc d → ℝ≥0, Measurable p →
        (∀ t : ℝ≥0, 0 < t → ∀ x, (lbmLawFrom (specGMC d γ β (h ω)) x).map (fun q => q.path t) =
          (specGMC d γ β (h ω)).withDensity fun y => (p ((t : ℝ), x, y) : ℝ≥0∞)) →
        ∀ x, ∀ᵐ y ∂(specGMC d γ β (h ω)), ∀ χ : ℝ, 0 ≤ χ →
          ∫⁻ t in Set.Ioi (0 : ℝ), psiChi χ t * (p (t, x, y) : ℝ≥0∞) = specMoment (specGMC d γ β (h ω)) χ x y :=
  theoremB_kernel_of hγ (canonL1_of_subcritical hγ) (specPrereqs hγ.two_le) hPR hβ hh

end LBMHigherDim
