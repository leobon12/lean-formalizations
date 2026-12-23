import NonposCharge.Proofs.S11BindAsm
import NonposCharge.Proofs.S11BindSlab
import NonposCharge.Proofs.S11BindMark
import NonposCharge.Proofs.S11BindConn
import NonposCharge.Proofs.S11BindTube
import NonposCharge.Proofs.S11BindWall
import NonposCharge.Proofs.S11BindEasy
import NonposCharge.Proofs.S11BindArc
import NonposCharge.Proofs.S11BindNum

/-!
# `prop:binding` from its four inputs

All steps `Step01` ... `Step15` are proved; the only hypotheses are the statements of `restoration`, `contact_solid_slab`, `finite_points` and `mark_shape`.
-/

set_option autoImplicit false

namespace NonposCharge.Proofs.Bind

/-- **Proposition 11.13** (`prop:binding`), from Lemmas 11.7, 11.8, 11.10 and 11.5. -/
theorem binding_of_inputs (hR : InRestoration) (hSl : InSlab) (hF : InFinite) (hM : InMark) : Target :=
  binding_of_steps hR hSl hF hM step01 step02 step03 step04 step05 step06 step07 step08 step09 step10 step11 step12 step13 step14 step15

/-- The same with the types written out. -/
theorem exists_binding_profile_of_inputs (hR : InRestoration) (hSl : InSlab) (hF : InFinite) (hM : InMark) : Target :=
  binding_of_inputs hR hSl hF hM

end NonposCharge.Proofs.Bind
