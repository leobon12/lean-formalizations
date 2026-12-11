import PositiveQMetric.Prelim.E24CappedLabels
import PositiveQMetric.S11.Prop112Allowed
import PositiveQMetric.A112.Interfaces.I09Close
import PositiveQMetric.A112.Interfaces.I11Close
import PositiveQMetric.A112.Interfaces.I11Close2
import PositiveQMetric.A112.Interfaces.I11Close3
import PositiveQMetric.A112.Interfaces.I11Close4
import PositiveQMetric.A112.Interfaces.TransferAssembly
import PositiveQMetric.A112.Interfaces.TransferInputs
import PositiveQMetric.A112.Interfaces.TransferProjection
import PositiveQMetric.A112.S11.CubeCoordinates
import PositiveQMetric.A112.S11.FieldPairings
import PositiveQMetric.A112.S11.FieldPairingsAssembly
import PositiveQMetric.A112.S11.LFPPAlmostSure
import PositiveQMetric.A112.S11.LFPPArray
import PositiveQMetric.A112.S11.LFPPCoupling
import PositiveQMetric.A112.S11.LFPPFieldFacts
import PositiveQMetric.A112.S11.LFPPRealization
import PositiveQMetric.A112.S11.NoiseKeeping
import PositiveQMetric.A112.S12.BridgedLFPP
import PositiveQMetric.A112.S12.BridgedLFPPProbability

/-! PR-SV-11 round 8 (ruling Q27): the declarations of `PositiveQMetric.Prelim.E24CappedLabels` that depend on
`S11Prop112`, restated for the allowed-cutoff form `S11Prop112A` (suffix `A`). Generated
copy; proofs unchanged except for the renaming. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces

/-- **Both orders of the I11 bundle's label input, in dense form.** For a canonical
`PreStrong` pair with the bundle's own data (common profile `c` a rescaling profile of `E`,
the two `I11DensityInput`s that give Corollary 13.9's comparison), the dense label input
holds in both orders for all sufficiently small `aH` and `p*`, every comparison constant and
every cap, given the locality inputs. SV-13.3's quantile: for `E` from IF-11 round 3
(`i11_middleCrossing_of_profileA`); for `D` by transfer along Corollary 13.9's upper
comparison `E ≤ C D` (`e24_middleCrossing_of_upper`). -/
theorem e24_i11_denseLabels_bothA (p : Parameters) (H : XferS11InputsA p)
    (est : UniformEstimates p) {D E : Rule p} (hD : Canonical p D) (hDpre : PreStrong p D)
    (hE : Canonical p E) (hEpre : PreStrong p E) {c cD cE : ℝ → ℝ} (hc0 : ∀ r, 0 ≤ c r)
    (hprof : I11RescalingProfile p E c) (hcD : ∀ r, 0 < r → 0 < cD r)
    (hcE : ∀ r, 0 < r → 0 < cE r) (hdDE : I11DensityInput p D E cD cE)
    (hdED : I11DensityInput p E D cE cD) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hlocDE : E24CappedLabelLocalityInput p D E c a b)
    (hlocED : E24CappedLabelLocalityInput p E D c a b) :
    ∃ aH₀ pS₀ : ℝ, 0 < aH₀ ∧ 0 < pS₀ ∧ ∀ aH pStar C₀ AH : ℝ, 0 < aH → aH ≤ aH₀ →
      pStar ≤ pS₀ →
      E24DenseLabelConcentrationInput (i11Law p) (i11Metric D) (i11Metric E) (i11RawUnit p c)
        C₀ aH AH pStar ∧
      E24DenseLabelConcentrationInput (i11Law p) (i11Metric E) (i11Metric D) (i11RawUnit p c)
        C₀ aH AH pStar := by
  have hcrossE : S18MiddleCrossingQuantileInput (i11Law p) (i11Metric E) (i11RawUnit p c) :=
    i11_middleCrossing_of_profileA H hprof
  have hDE := i11_profileDense_of_splitA H hD hDpre hE hEpre (i11_denseSplit_of_densityA H est hD hE hdDE)
  have hED := i11_profileDense_of_splitA H hE hEpre hD hDpre (i11_denseSplit_of_densityA H est hE hD hdED)
  obtain ⟨C, hC, -, hup, -⟩ := i11_comparison hcD hcE hDE hED
    (i11_pointFiniteness_of_xferA H hD) (i11_pointFiniteness_of_xferA H hE)
  have hcrossD : S18MiddleCrossingQuantileInput (i11Law p) (i11Metric D) (i11RawUnit p c) :=
    e24_middleCrossing_of_upper hC hup.2 hcrossE
  obtain ⟨a₁, p₁, ha₁, hp₁, h₁⟩ := e24_denseLabels_of_locality p hD hE hc0 ha hab hlocDE hcrossD
  obtain ⟨a₂, p₂, ha₂, hp₂, h₂⟩ := e24_denseLabels_of_locality p hE hD hc0 ha hab hlocED hcrossE
  refine ⟨min a₁ a₂, min p₁ p₂, lt_min ha₁ ha₂, lt_min hp₁ hp₂,
    fun aH pStar C₀ AH haH haHle hpS => ⟨?_, ?_⟩⟩
  · exact h₁ aH pStar C₀ AH haH (haHle.trans (min_le_left _ _)) (hpS.trans (min_le_left _ _))
  · exact h₂ aH pStar C₀ AH haH (haHle.trans (min_le_right _ _)) (hpS.trans (min_le_right _ _))

end PositiveQMetric

