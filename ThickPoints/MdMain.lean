import ThickPoints.MdCore
import ThickPoints.HcMain

/-!
# Step H10: the bands of a white noise form a `BandSystem` with constants independent of the dimension
-/

set_option autoImplicit false

namespace ThickPoints.Md

/-- **H10.** The bands of a white noise with the kernel of H1 form a `BandSystem`, with constants independent of `d` and `k`. -/
theorem main_H10 : RT7.StH10 := main_H10_of Hc.main_H2

end ThickPoints.Md
