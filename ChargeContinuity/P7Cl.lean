import ChargeContinuity.P7
import ChargeContinuity.B9
import ChargeContinuity.P2
import ChargeContinuity.P6

/-!
# `StP7` from `StD1`, `StD4`, `StP5`

The other steps which `StP7` uses (`StB7`, `StB9`, `StB10`, `StP2`, `StP4`, `StP6`) are put in; the statements of `StD1`, `StD4`, `StP5` are hypotheses.
-/

set_option autoImplicit false
noncomputable section
open PositiveQMetric StrongConfluence
open ChargeContinuity.Skel

namespace ChargeContinuity.P7

theorem main_closed {d : ℕ} [NeZero d] {K : NoiseKernel d} (hd : 2 ≤ d) (hD1 : StD1 d) (hD4 : StD4 d) (hP5 : StP5 K) : StP7 K := by
  have hB5 : StB5 d K := B5.main (B3.main K)
  have hB7 : StB7 d K := B7.main hB5 (B6.main hB5)
  have hB9 : StB9 d K := B9.main K
  have hP2 : StP2 K := P2.main hd K hB7 hB9 hD1
  have hP4 : StP4 K := P4.main hd hB7 hD1 hD4
  exact main hd hB7 hB9 hD1 hP2 hP4 (P6.main hd K hP2 hP4 hP5 hD1 hB7)

end ChargeContinuity.P7
