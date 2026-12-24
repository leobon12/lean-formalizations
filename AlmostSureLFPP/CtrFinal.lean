import AlmostSureLFPP.CtrMain
import AlmostSureLFPP.JonMain
import AlmostSureLFPP.ImpMain

/-!
# Step J4 (one contraction step), final theorem: J1 (chain form) and J3 are proved
-/

set_option autoImplicit false

namespace AlmostSureLFPP.Ctr

/-- **J4 (one contraction step)** -/
theorem main (d : ℕ) : Skel.StJ4 d := main_of Jon.main_b (Imp.main d)

end AlmostSureLFPP.Ctr
