import PositiveQMetric.Prelim.E24I11Density
import PositiveQMetric.S11.Prop112Allowed
import PositiveQMetric.A112.Interfaces.I09Close
import PositiveQMetric.A112.Interfaces.I11Close
import PositiveQMetric.A112.Interfaces.I11Close2
import PositiveQMetric.A112.Interfaces.I11Close3
import PositiveQMetric.A112.Interfaces.I11Close4
import PositiveQMetric.A112.Interfaces.TransferAssembly
import PositiveQMetric.A112.Interfaces.TransferInputs
import PositiveQMetric.A112.Interfaces.TransferProjection
import PositiveQMetric.A112.Prelim.E24CappedLabels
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

/-! PR-SV-11 round 8 (ruling Q27): the declarations of `PositiveQMetric.Prelim.E24I11Density` that depend on
`S11Prop112`, restated for the allowed-cutoff form `S11Prop112A` (suffix `A`). Generated
copy; proofs unchanged except for the renaming. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces

/-- **IF-11's Lemma 2.9 premises for one canonical pair, both orders, in one statement.**
From SV-14.14's event bound on rational annuli (both orders), the locality of mixed success
and of the capped-witness/lower-crossing events (both orders), the bundle's profile data and
XFER-1's bundle: the two `I11DensityInput`s, and the dense label input of Lemma 13.29 in both
orders for every `aH ≤ aH₀`, `p* ≤ p₀`, comparison constant and cap. -/
theorem e24_i11_pair_lemma29_inputsA (p : Parameters) (H : XferS11InputsA p)
    (est : UniformEstimates p) {D E : Rule p} (hD : Canonical p D) (hDpre : PreStrong p D)
    (hE : Canonical p E) (hEpre : PreStrong p E) {c cD cE : ℝ → ℝ} (hc0 : ∀ r, 0 ≤ c r)
    (hprof : I11RescalingProfile p E c) (hcD : ∀ r, 0 < r → 0 < cD r)
    (hcE : ∀ r, 0 < r → 0 < cE r)
    (hfullDE : S14.FullMixedEventBoundOn S14.RatDyadic (i11Law p)
      (fun h => S14.LSCMetric.toFin (D h)) (fun h => S14.LSCMetric.toFin (E h))
      (fun r => cE r / cD r))
    (hfullED : S14.FullMixedEventBoundOn S14.RatDyadic (i11Law p)
      (fun h => S14.LSCMetric.toFin (E h)) (fun h => S14.LSCMetric.toFin (D h))
      (fun r => cD r / cE r))
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hmixDE : E24MixedSuccessLocalTestInput p D E a b)
    (hmixED : E24MixedSuccessLocalTestInput p E D a b)
    {a' b' : ℝ} (ha' : 0 < a') (hab' : a' < b')
    (hlabDE : E24CappedLabelLocalityInput p D E c a' b')
    (hlabED : E24CappedLabelLocalityInput p E D c a' b') :
    I11DensityInput p D E cD cE ∧ I11DensityInput p E D cE cD ∧
    ∃ aH₀ pS₀ : ℝ, 0 < aH₀ ∧ 0 < pS₀ ∧ ∀ aH pStar C₀ AH : ℝ, 0 < aH → aH ≤ aH₀ →
      pStar ≤ pS₀ →
      E24DenseLabelConcentrationInput (i11Law p) (i11Metric D) (i11Metric E) (i11RawUnit p c)
        C₀ aH AH pStar ∧
      E24DenseLabelConcentrationInput (i11Law p) (i11Metric E) (i11Metric D) (i11RawUnit p c)
        C₀ aH AH pStar := by
  obtain ⟨hdDE, hdED⟩ := e24_i11DensityInput_both p hfullDE hfullED ha hab hmixDE hmixED
  exact ⟨hdDE, hdED, e24_i11_denseLabels_bothA p H est hD hDpre hE hEpre hc0 hprof hcD hcE
    hdDE hdED ha' hab' hlabDE hlabED⟩

end PositiveQMetric

