import ChargeContinuity.C8Main
import ChargeContinuity.C1Main
import ChargeContinuity.C2Close
import ChargeContinuity.C4
import ChargeContinuity.C6
import ChargeContinuity.C7
import ChargeContinuity.B9

/-!
# `StC8` without hypotheses, from `StC1`, `StC1n`, `StC2`, `StC4` (with `StB9`), `C6`, `StC7`
-/

set_option autoImplicit false
open PositiveQMetric
namespace ChargeContinuity.C8
open Skel

variable (d : ℕ) [NeZero d]

theorem closed_m : StC8m d := main_m (C1.main_n d) (C1.main d) (C2.closed d) (C4.main fun K => B9.main K) (C6.main_a d) (C6.main_b d) C7.main

theorem closed : StC8 d := main (C1.main_n d) (C1.main d) (C2.closed d) (C4.main fun K => B9.main K) (C6.main_a d) (C6.main_b d) C7.main

end ChargeContinuity.C8
