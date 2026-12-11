import PositiveQMetric.S10.BridgedXferFinal
import PositiveQMetric.S11.Prop112Allowed
import PositiveQMetric.A112.Interfaces.TransferInputs
import PositiveQMetric.A112.Interfaces.TransferProjection
import PositiveQMetric.A112.S11.CubeCoordinates
import PositiveQMetric.A112.S11.LFPPAlmostSure
import PositiveQMetric.A112.S11.LFPPArray
import PositiveQMetric.A112.S11.LFPPCoupling
import PositiveQMetric.A112.S11.LFPPFieldFacts
import PositiveQMetric.A112.S11.LFPPRealization
import PositiveQMetric.A112.S12.BridgedLFPP
import PositiveQMetric.A112.S12.BridgedLFPPProbability

/-! PR-SV-11 round 8 (ruling Q27): the declarations of `PositiveQMetric.S10.BridgedXferFinal` that depend on
`S11Prop112`, restated for the allowed-cutoff form `S11Prop112A` (suffix `A`). Generated
copy; proofs unchanged except for the renaming. -/

set_option autoImplicit false

noncomputable section

open Filter

namespace PositiveQMetric

open Assembly Interfaces S11

/-- **`Interfaces.XferS11InputsA p` from the SV-10.6 output** (alternative to
`s10x_xferS11Inputs_final`, avoiding B2's localized bundle): `I1, I2c, I3` from
`S10B2VanishingInputs p`; `I2`, `I8` carried. -/
theorem s10x_xferS11Inputs_of_vanishingA (p : Parameters) (hQ : 0 < Q p)
    (hvan : S10B2VanishingInputs p)
    (hI2 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11Prop112A p ε))
    (hI8 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11Prop82 p ε)) :
    XferS11InputsA p := by
  have hU := s10x_uniformEstimates_of_vanishing p hQ hvan
  exact ⟨hQ, s10x_normalizerRatio p hU, s10x_inverseCrossing p hU, s10x_internalPointMoment p hU,
    hI2, hI8⟩

end PositiveQMetric

