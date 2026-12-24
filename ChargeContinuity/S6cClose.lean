import ChargeContinuity.S6c
import ChargeContinuity.S6aClose

/-!
# `StS6c` from `StS6a`
-/

namespace ChargeContinuity.S6c

theorem closed {d : ℕ} [NeZero d] (hd : 2 ≤ d) : Skel.StS6c d := main hd (S6a.closed hd)

end ChargeContinuity.S6c
