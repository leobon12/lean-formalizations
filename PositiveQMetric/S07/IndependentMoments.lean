import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic

/-!
# Independent coarse/fine moment comparison

Local integration helper for SV-07.14, paper Lemma 7.5/(7.7), text
lines 1626–1646. Finiteness is proved by domination before integration.
No Gaussian estimate or point-distance bound is hidden in this lemma.
-/

noncomputable section
open MeasureTheory ProbabilityTheory

namespace PositiveQMetric

theorem independent_product_moment_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {D Y Z : Ω → ℝ} {p : ℝ} (hp : 0 < p)
    (hD : AEMeasurable D P) (hD0 : ∀ᵐ ω ∂P, 0 ≤ D ω)
    (hY0 : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hZ0 : ∀ᵐ ω ∂P, 0 ≤ Z ω)
    (hYZ : IndepFun Y Z P)
    (hYint : Integrable (fun ω => (Y ω) ^ p) P)
    (hZint : Integrable (fun ω => (Z ω) ^ p) P)
    (hbound : ∀ᵐ ω ∂P, D ω ≤ Y ω * Z ω) :
    Integrable (fun ω => (D ω) ^ p) P ∧
      (∫ ω, (D ω) ^ p ∂P) ≤
        (∫ ω, (Y ω) ^ p ∂P) * (∫ ω, (Z ω) ^ p ∂P) := by
  have hpow : Measurable (fun x : ℝ => x ^ p) := by fun_prop
  have hind : IndepFun (fun ω => (Y ω) ^ p) (fun ω => (Z ω) ^ p) P :=
    hYZ.comp hpow hpow
  have hprod : Integrable (fun ω => (Y ω) ^ p * (Z ω) ^ p) P :=
    hind.integrable_mul hYint hZint
  have hDpow : AEStronglyMeasurable (fun ω => (D ω) ^ p) P :=
    (hpow.comp_aemeasurable hD).aestronglyMeasurable
  have hpow0 : ∀ᵐ ω ∂P, 0 ≤ (D ω) ^ p := hD0.mono fun _ h => Real.rpow_nonneg h _
  have hle : ∀ᵐ ω ∂P, (D ω) ^ p ≤ (Y ω) ^ p * (Z ω) ^ p := by
    filter_upwards [hD0, hY0, hZ0, hbound] with ω hDω hYω hZω hω
    rw [← Real.mul_rpow hYω hZω]
    exact Real.rpow_le_rpow hDω hω hp.le
  have hDint := hprod.mono_nonneg hDpow hpow0 hle
  refine ⟨hDint, (integral_mono_ae hDint hprod hle).trans_eq ?_⟩
  exact hind.integral_fun_mul_eq_mul_integral
    hYint.aestronglyMeasurable hZint.aestronglyMeasurable

end PositiveQMetric
