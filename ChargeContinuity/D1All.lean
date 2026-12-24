import ChargeContinuity.D1
import ChargeContinuity.B1
import ChargeContinuity.B2
import ChargeContinuity.B3
import ChargeContinuity.B5Main

/-!
# `StD1`

`StD1` from `StB1`, `StB2`, `StB3`, `StB5`.
-/

set_option autoImplicit false

namespace ChargeContinuity.D1

/-- **`StD1`**, no hypotheses but `2 ≤ d` -/
theorem closed {d : ℕ} [NeZero d] (hd : 2 ≤ d) : Skel.StD1 d := main hd (fun K => B2.main (B1.main K)) fun K => B5.main (B3.main K)

end ChargeContinuity.D1
