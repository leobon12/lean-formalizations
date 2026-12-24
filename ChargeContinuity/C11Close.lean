import ChargeContinuity.C11
import ChargeContinuity.B1
import ChargeContinuity.B2
import ChargeContinuity.B6Main
import ChargeContinuity.B7
import ChargeContinuity.C1Main

/-!
# `StC11` from `StC8`, `StC9` and `StB5`

`StB6` and `StB7` follow from `StB5`. So Proposition 3.1 follows from the statements `StC8m`, `StC9`, `StB5`.
-/

set_option autoImplicit false
open ChargeContinuity.Skel

namespace ChargeContinuity.C11
variable {d : ℕ} [NeZero d]

/-- **`StC11`, transfer to the edges**, from `StB5` -/
theorem main_t' (hB5 : ∀ K : PositiveQMetric.NoiseKernel d, StB5 d K) : StC11t d := main_t fun K => B7.main (hB5 K) (B6.main (hB5 K))

/-- **`StC11`, Proposition 3.1**, from the statements of `StC8`, `StC9`, `StB5` -/
theorem main' (hC8m : StC8m d) (hC9 : StC9 d) (hB5 : ∀ K : PositiveQMetric.NoiseKernel d, StB5 d K) : StC11 d :=
  main (C1.main d) hC8m hC9 (fun K => B2.main (B1.main K)) (fun K => B6.main (hB5 K)) fun K => B7.main (hB5 K) (B6.main (hB5 K))

end ChargeContinuity.C11
