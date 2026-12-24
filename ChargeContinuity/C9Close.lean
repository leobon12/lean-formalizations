import ChargeContinuity.C9
import ChargeContinuity.B3
import ChargeContinuity.B5Main
import ChargeContinuity.B6Main

/-! # `StC9` without hypotheses: `StB7` from `StB5`, `StB6` (`B7.main`), `StB6` from `StB5` (`B6.main`), `StB5` from `StB3` (`B5.main`), `StB3` (`B3.main`) -/

set_option autoImplicit false
open PositiveQMetric ChargeContinuity.Skel

namespace ChargeContinuity.C9
variable {d : ℕ} [NeZero d]

/-- `StC9` from `StB5` alone -/
theorem of_B5 (hB5 : ∀ K : NoiseKernel d, StB5 d K) : StC9 d := main' hB5 fun K => B6.main (hB5 K)

/-- `StC9` from `StB3` alone -/
theorem of_B3 (hB3 : ∀ K : NoiseKernel d, StB3 d K) : StC9 d := of_B5 fun K => B5.main (hB3 K)

/-- **`StC9`** -/
theorem closed (d : ℕ) [NeZero d] : StC9 d := of_B3 B3.main

end ChargeContinuity.C9
