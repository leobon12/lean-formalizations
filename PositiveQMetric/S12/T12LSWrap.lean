import PositiveQMetric.S12.T12LSMain
import PositiveQMetric.S01.T15Conv

/-!
# T12-LS: consumers

* `t12ls_localShell_of_fields`: `S15.I11LocalShellInput p` from `0 < Q p` and fields
  `convBernstein`, `stdCapped` of `Theorem12OpenInputs6` (through `asm6_xferS11InputsA`).
* `t12ls_cappedOccupationField`: hence field `cappedOccupation` of `Theorem12OpenInputs6`
  (`ASM5CappedOccupationField p`) from the same two fields, by T15-CONV's
  `t15conv_cappedOccupationField`.
-/

set_option autoImplicit false
noncomputable section

namespace PositiveQMetric.T12LS

open Assembly Interfaces S11 S01

/-- **Lemma 12.9, local form, from fields `convBernstein` and `stdCapped`.** -/
theorem t12ls_localShell_of_fields (p : Parameters) (hQ : 0 < Q p)
    (hb : S10yConvBernsteinInputs p) (hs : S11StdCappedInput p) : S15.I11LocalShellInput p :=
  t12ls_localShell p (asm6_xferS11InputsA p hQ hb hs) hs

/-- **Field `cappedOccupation` of `Theorem12OpenInputs6` from fields `convBernstein` and
`stdCapped`.** -/
theorem t12ls_cappedOccupationField (p : Parameters) (hQ : 0 < Q p)
    (hb : S10yConvBernsteinInputs p) (hs : S11StdCappedInput p) : ASM5CappedOccupationField p :=
  t15conv_cappedOccupationField p (asm6_xferS11InputsA p hQ hb hs)
    (t12ls_localShell_of_fields p hQ hb hs)

/-- The same from a `Theorem12OpenInputs6` record: its `cappedOccupation` field is redundant. -/
theorem t12ls_cappedOccupationField_of_open6 (p : Parameters) (hQ : 0 < Q p)
    (h : Theorem12OpenInputs6 p) : ASM5CappedOccupationField p :=
  t12ls_cappedOccupationField p hQ h.convBernstein h.stdCapped

end PositiveQMetric.T12LS

#print axioms PositiveQMetric.T12LS.t12ls_localShell_of_fields
#print axioms PositiveQMetric.T12LS.t12ls_cappedOccupationField
#print axioms PositiveQMetric.T12LS.t12ls_cappedOccupationField_of_open6
