import ChargeContinuity.B1Main
import ChargeContinuity.A4

/-!
# The lower tail of displacements

`main : Skel.StB1 d K`: `main_of` (`B1Main.lean`) with `StA4` (`A4.main`). Parts: `B1Num` (numbers), `B1Det` (paths and chains of cells), `B1Mark` (bad sites), `B1Main` (assembly).
-/

set_option autoImplicit false
noncomputable section
open PositiveQMetric

namespace ChargeContinuity.B1

/-- **`StB1`** -/
theorem main {d : ℕ} [NeZero d] (K : NoiseKernel d) : Skel.StB1 d K := main_of (A4.main K)

end ChargeContinuity.B1
