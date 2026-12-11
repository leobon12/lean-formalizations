import PositiveQMetric.Interfaces.I15S21
import PositiveQMetric.A112.Interfaces.TransferAssembly

/-!
# I15 on the plan of record (`Theorem12OpenInputs5A`, ruling Q27)

`S01.sv01_21_theorem_1_2_open5A` builds the transfer bundle `XferS11InputsA p` from the fields
`convBernstein` and `prop112` (`asm5_xferS11InputsA`). From it, I13 is `xfer_i13_holdsA` and
Proposition 12.7's rational density for canonical rules is `xfer_ae_localIntrinsicRationalDensityA`.
With these, the field `strongRigidity` of `Theorem12OpenInputs5A` follows from `XferS11InputsA` and
IF-15's remaining inputs `I15S21Inputs` (or the sharpest forms `I15S21SublevelInputs`,
`I15S21SublevelD3Inputs`). No interface hypothesis and no enhanced-limit input is used.
-/

set_option autoImplicit false
noncomputable section

namespace PositiveQMetric.Interfaces

open Assembly

/-- **Theorem 1.2's field `strongRigidity` from the transfer bundle and `I15S21Inputs`.** -/
theorem i15_holds_s21_xferA (p : Parameters) (xfer : XferS11InputsA p)
    (hin : I15S21Inputs p) : StrongRigidityStatement p :=
  i15_holds_s21_of p (xfer_i13_holdsA xfer)
    (fun _ hCan => xfer_ae_localIntrinsicRationalDensityA xfer hCan) hin

/-- The same with PR-SV-21's sharpest data, all `d`. -/
theorem i15_holds_s21_sublevel_xferA (p : Parameters) (xfer : XferS11InputsA p)
    (hin : I15S21SublevelInputs p) : StrongRigidityStatement p :=
  i15_holds_s21_xferA p xfer (i15S21Inputs_of_sublevel hin)

/-- The same with PR-SV-21's sharpest data, `d ≤ 3` (unit-window decoupling proved). -/
theorem i15_holds_s21_sublevel_d3_xferA (p : Parameters) (hd3 : p.d ≤ 3)
    (xfer : XferS11InputsA p) (hin : I15S21SublevelD3Inputs p) : StrongRigidityStatement p :=
  i15_holds_s21_xferA p xfer (i15S21Inputs_of_sublevelD3 hd3 hin)

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i15_holds_s21_xferA
#print axioms PositiveQMetric.Interfaces.i15_holds_s21_sublevel_xferA
#print axioms PositiveQMetric.Interfaces.i15_holds_s21_sublevel_d3_xferA
