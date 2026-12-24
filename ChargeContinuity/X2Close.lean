import ChargeContinuity.X2
import ChargeContinuity.B9
import ChargeContinuity.C9
import ChargeContinuity.C11Close

/-!
# `StX2` from `StC8m`

`StB9` is put in, and `StC11` from `StC8m` (the mean of `g` in `StC8`).
-/

set_option autoImplicit false
open PositiveQMetric
open ChargeContinuity.Skel

namespace ChargeContinuity.X2

variable {d : ℕ} [NeZero d]

/-- **`StX2`** from `StC11` -/
theorem main_c11 (hd : 2 ≤ d) (hC11 : StC11 d) : StX2 d := main hd B9.main hC11

/-- **`StX2`** from the mean of `g` in `StC8` -/
theorem main' (hd : 2 ≤ d) (hC8m : StC8m d) : StX2 d :=
  have h5 : ∀ K : NoiseKernel d, StB5 d K := fun K => B5.main (B3.main K)
  main_c11 hd (C11.main' hC8m (C9.main' h5 fun K => B6.main (h5 K)) h5)

end ChargeContinuity.X2
