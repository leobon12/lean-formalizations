import PositiveQMetric.Bridges.IndepPairMixedLocality
import PositiveQMetric.A112.Interfaces.TransferInputs

/-!
# INDEP-1 (redirect, ruling Q27): field 5 from the retyped bundle `XferS11InputsA`

Ruling Q27(a) retypes `XferS11Inputs.I2` to the allowed form `S11Prop112A` (bundle
`XferS11InputsA`, PR-SV-11's `PositiveQMetric.A112`). The geometric input of
`asm5_pairMixedLocality_of_geometry` comes from that bundle just as from the old one: every
realization has bounded balls, germ access and local intrinsic rational density, and the
projection transfers them (`xfer_canonical_of_realization'A`).

Kept in its own file so that the main result (`IndepPairMixedLocality`) does not depend on the
unlanded A112 tree.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace PositiveQMetric.Bridges

open Assembly Interfaces

/-- `IndepCanonicalGeometry` from the retyped bundle `XferS11InputsA` (ruling Q27). -/
theorem indepCanonicalGeometry_of_xferA {p : Parameters} (H : XferS11InputsA p) :
    IndepCanonicalGeometry p := fun D hD => by
  filter_upwards [I13CanonicalBoundedBallsInput_holdsA H D hD,
    xfer_canonical_of_realization'A H hD (Q := fun _ M => BoundedPathGermAccessInput M.toExtMetric)
      (fun _ ρ => ρ.boundedPathGermAccessInput p.dimension),
    xfer_ae_localIntrinsicRationalDensityA H hD] with h h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- **Field 5 of `Theorem12OpenInputs5` from the retyped bundle** `XferS11InputsA`. -/
theorem asm5_pairMixedLocality_of_xferA (p : Parameters) (H : XferS11InputsA p) :
    S01.ASM5PairMixedLocalityInput p :=
  asm5_pairMixedLocality_of_geometry p (indepCanonicalGeometry_of_xferA H)

end PositiveQMetric.Bridges

#print axioms PositiveQMetric.Bridges.indepCanonicalGeometry_of_xferA
#print axioms PositiveQMetric.Bridges.asm5_pairMixedLocality_of_xferA
