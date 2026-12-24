import AlmostSureLFPP.NeaMain
import AlmostSureLFPP.FatMain

/-!
# J12, with J9 (`Fat.main`) put in
-/

set_option autoImplicit false

namespace AlmostSureLFPP.Nea

/-- **J12(b)**, unconditional -/
theorem full_b : Skel.StJ12b := main_b (Fat.main 2)

/-- **J12**, unconditional -/
theorem full (d : ℕ) [NeZero d] : Skel.StJ12a d ∧ Skel.StJ12b := main d (Fat.main 2)

end AlmostSureLFPP.Nea
