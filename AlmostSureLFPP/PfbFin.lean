import AlmostSureLFPP.PfbMain
import AlmostSureLFPP.BctMain
import AlmostSureLFPP.BdiMain

/-!
# Step C3, `d = 2`: from B3s and C2 (B2 and B3b are proved for `d = 2`)
-/

namespace AlmostSureLFPP.Pfb

/-- **Step C3, `d = 2`.** -/
theorem main (hB3s : Skel.StB3s 2) (hC2 : Skel.StC2) : Skel.StC3b := main_of Bct.main_two hB3s Bdi.main_two hC2

end AlmostSureLFPP.Pfb
