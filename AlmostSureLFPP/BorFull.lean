import AlmostSureLFPP.BorMain
import AlmostSureLFPP.PdiFull

/-!
# Step C11: in the plane the limit is a function of the field

The two hypotheses of `main_of`, B6b and MANY, are proved for `d = 2` (`PdiFull`: `many_two`, `b6_two`, `b6r_two`).
-/

set_option autoImplicit false

namespace AlmostSureLFPP.Bor

/-- **Step C11**: in the plane the limit is a Borel function of the field. -/
theorem main : Skel.StC11 := main_of (Skel.b6b_of Pdi.b6_two Pdi.b6r_two) Pdi.many_two

end AlmostSureLFPP.Bor
