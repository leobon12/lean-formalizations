import ChargeContinuity.D3
import ChargeContinuity.D1
import ChargeContinuity.D2

/-!
# `StD3`

`closed`: `StD3` from `StD1` (with `StB2`, `StB5`) and `StD2`.
-/

set_option autoImplicit false
open ChargeContinuity.Skel

namespace ChargeContinuity.D3

theorem closed {d : ℕ} [NeZero d] (hd : 2 ≤ d) : StD3 d :=
  main hd (D1.main hd (fun K => B2.main (B1.main K)) fun K => B5.main (B3.main K)) (D2.main hd)

end ChargeContinuity.D3
