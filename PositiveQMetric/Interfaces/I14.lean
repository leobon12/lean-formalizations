import PositiveQMetric.Interfaces.I14Normalization
import PositiveQMetric.Interfaces.I07Connectors
import PositiveQMetric.Interfaces.I08MetricConstruction
import PositiveQMetric.Interfaces.I09FieldDetermination
import PositiveQMetric.Interfaces.I10Reconstruction

/-!
# I14 (`Assembly.NormalizationStatement`, Theorem 13.35): the provider

`i14_holds_of_interfaces` (in `I14Normalization.lean`) proves I14 from the
predecessor interfaces I07–I10 and the single named input
`I14OriginalSpaceGoodInput` (SV-12.18 on the projected class). Here those
predecessor interfaces are discharged by their landed providers
(`i07_holds`, `i08_holds`, `i09_holds`, `i10_holds`), whose own named inputs
become the inputs of I14. IF-10's original-space input is implied by the I14
input (`i14_originalSpaceGood_to_i10`), so it does not appear.
-/

set_option autoImplicit false
noncomputable section

namespace PositiveQMetric.Interfaces

open Assembly

/-- **I14, Theorem 13.35.** Under the standing source hypothesis `0 < Q p`,
from the named section inputs of I14 (SV-12.18 transfer), I07 (capped cores,
SV-08/SV-11.2), I08 (Lemma A.1 field realization, Proposition 11.2 success
bits), I09 (enhanced limit, SV-11.2/SV-12/SV-14) and I10 (Corollary 12.12). -/
theorem i14_holds (p : Parameters) (hQ : 0 < Q p)
    (hGood : I14OriginalSpaceGoodInput p)
    (hCappedCore : I07CappedCoreInput p)
    (hModel : I08FieldRealizationInput p) (hBits : I08SuccessBitsInput p)
    (hEnh : I09EnhancedLimitInput p)
    (hPoint : I10DeterministicPointFinitenessInput p) :
    NormalizationStatement p :=
  i14_holds_of_interfaces p (i07_holds p hQ hCappedCore) (i08_holds p hQ hModel hBits)
    (i09_holds p hEnh)
    (i10_holds p (i09_holds p hEnh) (i14_originalSpaceGood_to_i10 p hGood) hPoint) hGood

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i14_holds
