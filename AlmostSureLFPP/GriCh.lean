import AlmostSureLFPP.GriMain
import AlmostSureLFPP.SkelChB
import AlmostSureLFPP.SkelChB2

/-!
# Step B10, the form with the charge

`StRatec d → StB10c d`: the statement of B10 for the limit metrics whose `q` is the charge, from the rate for the same metrics.
-/

set_option autoImplicit false

namespace AlmostSureLFPP.Gri
open Skel

/-- **B10** at the charge, from the rate at the charge. -/
theorem main_ch (d : ℕ) [NeZero d] (hR : Skel.StRatec d) : Skel.StB10c d := fun hd ψ q D hq hD _ _ P _ W =>
  of_rate hd (fun {_} _ P' _ W' => hR hd ψ q D (Dir.pos_of_isLQGMetric hD) hq hD P' W') hD P W

end AlmostSureLFPP.Gri
