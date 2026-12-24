import ChargeContinuity.Q4
import ChargeContinuity.D3All

/-!
# `StQ4`
-/

set_option autoImplicit false
open PositiveQMetric StrongConfluence
open ChargeContinuity.Skel

namespace ChargeContinuity.Q4

theorem closed {d : ℕ} [NeZero d] (hd : 2 ≤ d) (K : NoiseKernel d) : StQ4 K := main hd (D3.closed hd)

end ChargeContinuity.Q4
