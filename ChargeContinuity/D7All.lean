import ChargeContinuity.D7
import ChargeContinuity.D1All
import ChargeContinuity.D2

/-!
# `StD7` without hypotheses, from the statements `StD1` and `StD2`
-/

namespace ChargeContinuity.D7
variable {d : ℕ} [NeZero d]

/-- **`StD7`(a), (b)** -/
theorem closed (hd : 2 ≤ d) : Skel.StD7 d := main hd (D1.closed hd) (D2.main hd)

/-- **`StD7`(c)** -/
theorem closed_c (hd : 2 ≤ d) : Skel.StD7c d := main_c hd (D1.closed hd) (D2.main hd)

end ChargeContinuity.D7
