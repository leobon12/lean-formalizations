import AlmostSureLFPP.LocRec
import AlmostSureLFPP.LocLim

/-!
# Step J19 (a), (b), collected

`main_a : Skel.StJ19a d` (`LocRec`) and `main_b : Skel.StJ19b d` (`LocLim`), without hypotheses.
-/

set_option autoImplicit false

namespace AlmostSureLFPP.Loc

example (d : ℕ) : Skel.StJ19a d ∧ Skel.StJ19b d := ⟨main_a d, main_b d⟩

end AlmostSureLFPP.Loc
