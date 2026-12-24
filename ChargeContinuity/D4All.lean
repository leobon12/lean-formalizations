import ChargeContinuity.D4
import ChargeContinuity.D1All

/-!
# `StD4`

`StD4` from `D4.main` and `StD1` (`D1.closed`).
-/

set_option autoImplicit false

namespace ChargeContinuity.D4

/-- **`StD4`**, no hypotheses but `2 ≤ d` -/
theorem closed {d : ℕ} [NeZero d] (hd : 2 ≤ d) : Skel.StD4 d := main hd (D1.closed hd)

end ChargeContinuity.D4
