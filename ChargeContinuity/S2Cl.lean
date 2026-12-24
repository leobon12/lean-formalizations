import ChargeContinuity.S2
import ChargeContinuity.P7Cl
import ChargeContinuity.P5
import ChargeContinuity.D4All
import ChargeContinuity.D6

/-!
# `StS2` from `StR9`

`StB7`, `StD1`, `StP7` are put in; Theorem 7.2 (`StR9`) is the only hypothesis.
-/

set_option autoImplicit false
noncomputable section
open PositiveQMetric StrongConfluence
open ChargeContinuity.Skel

namespace ChargeContinuity.S2

/-- `StP7` -/
theorem p7_closed {d : ℕ} [NeZero d] (hd : 2 ≤ d) (K : NoiseKernel d) : StP7 K := by
  have hB5 : StB5 d K := B5.main (B3.main K)
  have hB7 : StB7 d K := B7.main hB5 (B6.main hB5)
  exact P7.main_closed hd (D1.closed hd) (D4.closed hd) (P5.main hd (D6.main hd) (P4.main hd hB7 (D1.closed hd) (D4.closed hd)) hB7)

/-- **`StS2` from `StR9` alone** -/
theorem main_closed {d : ℕ} [NeZero d] (hd : 2 ≤ d) (hR9 : StR9 d) : StS2 d :=
  main hd (fun K => have hB5 : StB5 d K := B5.main (B3.main K); B7.main hB5 (B6.main hB5)) (D1.closed hd) (fun K => (p7_closed hd K).1) hR9

end ChargeContinuity.S2
