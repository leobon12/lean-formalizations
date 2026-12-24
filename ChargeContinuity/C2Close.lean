import ChargeContinuity.C2
import ChargeContinuity.B3
import ChargeContinuity.B5Main
import ChargeContinuity.B6Main
import ChargeContinuity.B7
import ChargeContinuity.C1Main

/-!
# `StC2` without hypotheses
-/

set_option autoImplicit false

namespace ChargeContinuity.C2

theorem closed (d : ℕ) [NeZero d] : Skel.StC2 d :=
  main (fun K => B7.main (B5.main (B3.main K)) (B6.main (B5.main (B3.main K)))) (C1.main_n d) (C1.main d)

end ChargeContinuity.C2
