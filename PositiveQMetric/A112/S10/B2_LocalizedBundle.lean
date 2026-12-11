import PositiveQMetric.S10.B2_LocalizedBundle
import PositiveQMetric.S11.Prop112Allowed
import PositiveQMetric.A112.Interfaces.TransferInputs
import PositiveQMetric.A112.Interfaces.TransferProjection
import PositiveQMetric.A112.S10.BridgedXferFinal
import PositiveQMetric.A112.S11.CubeCoordinates
import PositiveQMetric.A112.S11.LFPPAlmostSure
import PositiveQMetric.A112.S11.LFPPArray
import PositiveQMetric.A112.S11.LFPPCoupling
import PositiveQMetric.A112.S11.LFPPFieldFacts
import PositiveQMetric.A112.S11.LFPPRealization
import PositiveQMetric.A112.S12.BridgedLFPP
import PositiveQMetric.A112.S12.BridgedLFPPProbability

/-! PR-SV-11 round 8 (ruling Q27): the declarations of `PositiveQMetric.S10.B2_LocalizedBundle` that depend on
`S11Prop112`, restated for the allowed-cutoff form `S11Prop112A` (suffix `A`). Generated
copy; proofs unchanged except for the renaming. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces S07 S11

/-- **XFER-1's `XferS11InputsA p` from (9.8) and S11's `I2`, `I8`** (PR-SV-10's
`s10x_xferS11Inputs_of_vanishingA`, with the vanishing output proved here). -/
theorem s10y_xferS11InputsA (p : Parameters) (hQ : 0 < Q p) (hb : S10yConvBernsteinInputs p)
    (hI2 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11Prop112A p ε))
    (hI8 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11Prop82 p ε)) :
    XferS11InputsA p :=
  s10x_xferS11Inputs_of_vanishingA p hQ (s10y_vanishingInputs p (s10y_localizedInputs p hb))
    hI2 hI8

end PositiveQMetric

