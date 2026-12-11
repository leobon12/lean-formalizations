import PositiveQMetric.S05.Inputs
import PositiveQMetric.Field.StationaryRealization

/-!
# Translation invariance of the actual stationary convolution field (F-0)

Discharges `FieldTranslationInput` (used for (5.1), SV-05.1) for the actual
continuous stationary convolution field of §2 built in F-0,
`X_n = H_{0,∞} * ρ_{2^-n}` realized as `mollifiedField ρ (dyadicScale n) (F ω)`
from a fine version `F` of the white-noise field: its law as a random
continuous function is invariant under every translation. The proof transfers
`convolutionIntegral_stationary` (F-0) through the pointwise a.e. identification
`stationaryField_ae_eq_integral` and `HigherDimLFPP.map_contField_eq_of_map_eq`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace PositiveQMetric

/-- **`FieldTranslationInput` for the F-0 stationary convolution field.** -/
theorem fieldTranslation_stationary {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) {F : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ F) (ρ : Mollifier d) :
    FieldTranslationInput P (fun n ω => mollifiedField ρ (dyadicScale (n : ℝ≥0)) (F ω)) := by
  intro n z
  have hp : ∀ φ : Test d, (fun ω => F ω φ) =ᵐ[P] W (KernelBand.wnsFine K 1 φ) := fun φ => by
    simpa only [fineVector_eq_wnsFine] using hF.ae_pairing φ
  have hev : ∀ x, Measurable (fun ω => stationaryField ρ (n : ℝ≥0) (F ω) x) := fun x =>
    (HigherDimLQGMetric.measurable_distOn_apply (mollifierTest ρ (dyadicScale n) x)).comp
      hF.measurable
  have hcz : ∀ ω, Continuous fun x => stationaryField ρ (n : ℝ≥0) (F ω) (z + x) := fun ω =>
    (continuous_stationaryField ρ n (F ω)).comp (continuous_const.add continuous_id)
  have hfun : P.map (fun ω x => stationaryField ρ (n : ℝ≥0) (F ω) (z + x)) =
      P.map (fun ω x => stationaryField ρ (n : ℝ≥0) (F ω) x) := by
    have h1 : P.map (fun ω x => stationaryField ρ (n : ℝ≥0) (F ω) (z + x)) =
        P.map (fun ω x => stationaryIntegral W K ρ n (z + x) ω) :=
      map_eq_of_forall_ae_eq (measurable_pi_iff.mpr fun x => hev (z + x)).aemeasurable
        (measurable_pi_iff.mpr fun x => hW.measurable _).aemeasurable
        (fun x => stationaryField_ae_eq_integral K ρ n hp (z + x))
    have h2 : P.map (fun ω x => stationaryField ρ (n : ℝ≥0) (F ω) x) =
        P.map (fun ω x => stationaryIntegral W K ρ n x ω) :=
      map_eq_of_forall_ae_eq (measurable_pi_iff.mpr fun x => hev x).aemeasurable
        (measurable_pi_iff.mpr fun x => hW.measurable _).aemeasurable
        (fun x => stationaryField_ae_eq_integral K ρ n hp x)
    rw [h1, h2]
    exact convolutionIntegral_stationary hW K ρ ⟨1, zero_lt_one⟩ (dyadicScale n) z
  have hcont := HigherDimLFPP.map_contField_eq_of_map_eq
    (H := fun x ω => stationaryField ρ (n : ℝ≥0) (F ω) (z + x))
    (H' := fun x ω => stationaryField ρ (n : ℝ≥0) (F ω) x) hcz (fun x => hev (z + x))
    (fun ω => continuous_stationaryField ρ n (F ω)) hev hfun
  have hm1 : Measurable (fun ω => (mollifiedField ρ (dyadicScale (n : ℝ≥0)) (F ω)).comp
      ⟨fun x => z + x, continuous_const.add continuous_id⟩) :=
    HigherDimLFPP.measurable_contField hcz (fun x => hev (z + x))
  have hm2 : Measurable (fun ω => mollifiedField ρ (dyadicScale (n : ℝ≥0)) (F ω)) :=
    (measurable_mollifiedField ρ _).comp hF.measurable
  exact ⟨hm1.aemeasurable, hm2.aemeasurable, hcont⟩

end PositiveQMetric

#print axioms PositiveQMetric.fieldTranslation_stationary
