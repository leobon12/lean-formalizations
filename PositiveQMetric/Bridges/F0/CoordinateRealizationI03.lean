import PositiveQMetric.Bridges.F0.CoordinateRealization
import PositiveQMetric.S06.BridgedI03

/-!
# The Parameters-level coordinate realization for I03 (packet COORD-1)

`S02SharpCoordinateRealizationInput p` (`PositiveQMetric/S06/BridgedI03.lean`, owner F-0) holds
for every parameter set, with the sharp band kernels as terminal kernels
(`s02SharpCoordinateRealizationInput`). Consequently I03's `S06AnnularPointExponentInput`
(Proposition 6.2) follows from the two remaining bridged inputs alone
(`s06_annularPointExponentInput_of_coord`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace PositiveQMetric.Bridges

open PositiveQMetric Interfaces Assembly

/-- **`S02SharpCoordinateRealizationInput` holds** (no input): every dyadic realization of the
sharp field has the shift-covariant coordinate realization, with `qₖ` the sharp band kernels. -/
theorem s02SharpCoordinateRealizationInput (p : Parameters) :
    S02SharpCoordinateRealizationInput p := by
  intro K Ω _ P W Y hY
  exact ⟨sharpKernelMap K, s02CoordinateRealizationInput_sharp hY.whiteNoise K _
    (s06_isSharpVersion_of_dyadic hY)⟩

/-- I03's `S06AnnularPointExponentInput` (Proposition 6.2, SV-06.16) from the attachment and
Lemma 5.4 inputs only; the coordinate-realization input is discharged. -/
theorem s06_annularPointExponentInput_of_coord (p : Parameters)
    (hatt : S04S05SharpAttachmentInput p) (hsrc : S05SharpLemma54Input p) :
    S06AnnularPointExponentInput p :=
  s06_annularPointExponentInput p (s02SharpCoordinateRealizationInput p) hatt hsrc

end PositiveQMetric.Bridges
