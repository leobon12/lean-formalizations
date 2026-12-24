import ChargeContinuity.S6a
import ChargeContinuity.S4a

/-!
# `StS6a` from the statements `StS4a` and `StS5`
-/

set_option autoImplicit false

namespace ChargeContinuity.S6a

/-- **`StS6a`**, the simultaneous data (low), (up) for a countable set of parameters -/
theorem closed {d : ℕ} [NeZero d] (hd : 2 ≤ d) : Skel.StS6a d := main' hd (S4a.main hd)

end ChargeContinuity.S6a
