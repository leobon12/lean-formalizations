import PositiveQMetric.Interfaces.I11Close3
import PositiveQMetric.S11.Prop112Allowed
import PositiveQMetric.A112.Interfaces.I09Close
import PositiveQMetric.A112.Interfaces.I11Close
import PositiveQMetric.A112.Interfaces.I11Close2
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

/-! PR-SV-11 round 8 (ruling Q27): the declarations of `PositiveQMetric.Interfaces.I11Close3` that depend on
`S11Prop112`, restated for the allowed-cutoff form `S11Prop112A` (suffix `A`). Generated
copy; proofs unchanged except for the renaming. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric.Interfaces

open Assembly

variable {d : ℕ}

variable {p : Parameters}

/-- **`I11ProfileDenseInput` from its two pieces.** SV-14.18's composition
`S14.comparison_of_profile_small_on_dense_blocks` at the pinned law, transported back from
the coordinates `Fin d → ℝ`. Finite geodesics of both rules come from Proposition 12.7:
XFER-1's bounded balls, the length property of `PreStrong`, and `S14.finiteGeodesics_toFin`.
Lower semicontinuity is that of the rules. This is the canonical-pair analogue of
`S14.strongProfileDense_of_density`. -/
theorem i11_profileDense_of_splitA (H : XferS11InputsA p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) {cD cE : ℝ → ℝ}
    (hsplit : I11DenseSplitInput p D E cD cE) : I11ProfileDenseInput p D E cD cE := by
  obtain ⟨αD, αE, hαD, hαE, hgerm, hdens⟩ := hsplit
  have hlenD := hDpre.length (i11Law p) id (i11_isNormalizedLGF_id p).1.isLGFPlusCont
  have hlenE := hEpre.length (i11Law p) id (i11_isNormalizedLGF_id p).1.isLGFPlusCont
  refine S14.profileDenseComparisonInput_of_comapEquiv (i11Law p) (i11Metric D) (i11Metric E)
    cD cE (S14.coordEquiv p.d) ?_
  refine S14.comparison_of_profile_small_on_dense_blocks p.dimension (i11Law p) _ _ cD cE
    hαD hαE ?_ hdens
  filter_upwards [hgerm, I13CanonicalBoundedBallsInput_holdsA H D hD,
    I13CanonicalBoundedBallsInput_holdsA H E hE, hlenD, hlenE] with h hg hBD hBE hLD hLE
  exact ⟨(S14.LSCMetric.toFin (E h)).2.2, S14.finiteGeodesics_toFin (D h) hLD hBD,
    S14.finiteGeodesics_toFin (E h) hLE hBE, hg.1, hg.2⟩

end PositiveQMetric.Interfaces

