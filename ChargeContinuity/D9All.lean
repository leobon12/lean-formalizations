import ChargeContinuity.D9
import ChargeContinuity.D8
import ChargeContinuity.D7All
import ChargeContinuity.D4All

/-!
# `StD9`

`Skel.StD9` from `D9.main` and the statements `StD1`, `StD4`, `StD7`, `StD8`.
-/

set_option autoImplicit false

namespace ChargeContinuity.D9

/-- **`StD9`**, no hypothesis left -/
theorem closed {d : ℕ} [NeZero d] (hd : 2 ≤ d) : Skel.StD9 d :=
  main hd (D7.closed hd) (D8.main hd (D1.closed hd) (D4.closed hd) (D7.closed hd))

end ChargeContinuity.D9
