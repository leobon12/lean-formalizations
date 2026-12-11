import PositiveQMetric.Interfaces.I11Close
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

/-! PR-SV-11 round 8 (ruling Q27): the declarations of `PositiveQMetric.Interfaces.I11Close` that depend on
`S11Prop112`, restated for the allowed-cutoff form `S11Prop112A` (suffix `A`). Generated
copy; proofs unchanged except for the renaming. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric.Interfaces

open Assembly

variable {p : Parameters}

/-- **`I11PointFinitenessInput`, discharged** (Corollary 12.12, SV-12.5), for every canonical
rule, from XFER-1's transfer of PR-SV-12's enhanced-coupling theorem. -/
theorem i11_pointFiniteness_of_xferA (H : XferS11InputsA p) {D : Rule p} (hD : Canonical p D) :
    I11PointFinitenessInput p D :=
  fun U hU hUc x hx y hy =>
    I10DeterministicPointFinitenessInput_holdsA H D hD ⟨U, hU⟩ hUc x y hx hy

/-- **`I11UnitSpeedGeodesicInput`, discharged** (Proposition 12.7, SV-11.14–SV-11.17), for every
canonical `PreStrong` rule. Bounded balls come from XFER-1 (SV-11.15 on every realization,
transferred). The length property is Definition 1.1(i) of the rule. -/
theorem i11_unitSpeedGeodesic_of_xferA (H : XferS11InputsA p) {D : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) : I11UnitSpeedGeodesicInput p D := by
  filter_upwards [I13CanonicalBoundedBallsInput_holdsA H D hD,
    hDpre.length (i11Law p) id (i11_isNormalizedLGF_id p).1.isLGFPlusCont] with h hB hL
  exact i11_unitSpeedGeodesic_of_balls (D h) hL hB

end PositiveQMetric.Interfaces

