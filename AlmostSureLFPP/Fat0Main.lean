import AlmostSureLFPP.Fat0Core
import AlmostSureLFPP.SkelJ2

/-! # J16 -/

set_option autoImplicit false
open Filter

namespace AlmostSureLFPP.Fat0

/-- **Step J16.** -/
theorem main : Skel.StJ16 := fun P _ A q hA h => compl_le P A q hA fun J => (h J).frequently

end AlmostSureLFPP.Fat0
