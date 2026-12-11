import PositiveQMetric.S05.FieldLocality
import PositiveQMetric.S05.FieldStationarity
import PositiveQMetric.S05.Quantiles
import PositiveQMetric.S05.FineShellDetection

/-!
# SV-05.1 and SV-05.4 for the actual stationary convolution field (F-0)

Instances of (5.1) and of the fine-shell detection of SV-05.4 for the F-0
convolution model `X_n = H_{0,∞} * ρ_(2^-n)` (`convField`), with its split
`G_(ℓ,n) = H_ℓ * ρ_(2^-n)` (`convCoarse`), `F_(ℓ,n) = (H_{0,∞} - H_ℓ) * ρ_(2^-n)`
(`convFine`). Translation invariance (`fieldTranslation_stationary`) and the
split (4.1) (`fineSplitInput_conv`) are proved, so (5.1) holds with no input,
and SV-05.4 needs only the SV-04.1 bridge `FiniteCutoffDistanceInput`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace PositiveQMetric

variable {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

theorem measurable_convField {W : WhiteNoiseIndex d → Ω → ℝ} {K : NoiseKernel d}
    {F : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ F) (ρ : Mollifier d)
    (n : ℕ) : Measurable (convField ρ F n) :=
  (measurable_mollifiedField ρ _).comp hF.measurable

/-- **(5.1) for the F-0 convolution field, no input.** -/
theorem low_crossing_quantile_le_point_conv {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) {F : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ F) (ρ : Mollifier d) (xi : ℝ)
    {R : ℕ} (hR : 0 < R) {p₀ q : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hbudget : ((R + 1 : ℕ) : ℝ) * (1 - q) ≤ 1 - p₀) (n : ℕ) :
    lowCrossingQuantile P (convField ρ F) xi p₀ R n ≤
      ((R + 1 : ℕ) : ℝ) * pointQuantile P (convField ρ F) xi q n :=
  low_crossing_quantile_le_point (Nat.pos_of_ne_zero (NeZero.ne d)) P (convField ρ F)
    (measurable_convField hF ρ) (fieldTranslation_stationary hW K hF ρ) xi hR hp₀ hp₁ hq₀ hq₁
    hbudget n

/-- **SV-05.4 for the F-0 convolution field.** The finite range `B` of the split
is fixed first; then for every admissible `θ, p₀` the detection holds. Only the
SV-04.1 bridge remains as an input. -/
theorem fine_shell_detection_conv {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) {F : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ F) (ρ : Mollifier d)
    (Hk : ℕ → Space d → Ω → ℝ) (hH : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (Hk k))
    (hbridge : FiniteCutoffDistanceInput d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {xi : ℝ}, 0 ≤ xi → ∀ {R : ℕ}, 0 < R → ∀ {p₀ : ℝ}, 0 < p₀ → p₀ < 1 →
      ∀ {theta : ℝ≥0∞}, theta ≤ 1 → (3 : ℝ≥0∞) ^ d * theta ≤ 2⁻¹ →
      ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + B)⌉₊ + 1) ^ d) →
      ∀ {M : ℕ}, 1 ≤ M → ∀ {w : ℝ}, 0 < w →
      ∃ CA : ℝ, 0 < CA ∧ ∃ cA : ℝ, 0 < cA ∧ ∃ ellA : ℕ, ∀ ell n : ℕ, ellA ≤ ell → ell ≤ n →
        ∃ E : Set Ω, MeasurableSet E ∧
          P.real Eᶜ ≤ CA * Real.exp ((d : ℝ) * ell * Real.log 2 - cA * (2 : ℝ) ^ ell) ∧
          ∀ ω ∈ E, ∀ m : ℝ, (∀ x ∈ obox (0 : Space d) M, m ≤ convCoarse ρ Hk hH ell n ω x) →
            ∀ (path : ℝ → Space d) (a b : ℝ), a ≤ b → ContinuousOn path (Icc a b) →
              MapsTo path (Icc a b) (obox (0 : Space d) M) →
              (∃ i, w ≤ |path b i - path a i|) →
              ENNReal.ofReal (rscale ell * lowCrossingQuantile P (convField ρ F) xi p₀ R (n - ell) *
                  Real.exp (xi * m)) ≤
                HigherDimLQGMetric.curveLengthWith
                  (weightedDistanceIn xi (convField ρ F n ω) univ) path a b := by
  obtain ⟨B, hB, hsplit⟩ := fineSplitInput_conv hW K hF ρ Hk hH
  refine ⟨B, hB, fun {xi} hxi {R} hR {p₀} hp₀ hp₁ {theta} htheta hcount hsmall {M} hM {w} hw => ?_⟩
  exact fine_shell_detection (Nat.pos_of_ne_zero (NeZero.ne d)) P hW (convField ρ F)
    (measurable_convField hF ρ) (convCoarse ρ Hk hH) (convFine ρ F Hk hH) hsplit hbridge hxi hR
    hp₀ hp₁ htheta hcount hsmall hM hw

end PositiveQMetric

#print axioms PositiveQMetric.low_crossing_quantile_le_point_conv
#print axioms PositiveQMetric.fine_shell_detection_conv
