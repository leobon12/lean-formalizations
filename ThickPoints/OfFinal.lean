import ThickPoints.OfMain
import ThickPoints.OfSmooth
import ThickPoints.NcFinal

/-!
# L8b, L8bPlane, P16 with Lemma 2.1 (`Nc.main_F8as`) put in

They follow from Lemma 2.2 in the form `RT1.StF9b`.
-/

set_option autoImplicit false

namespace ThickPoints.Of

theorem L8b_of_F9b (h9 : RT1.StF9b) : RT6.StL8b := main_L8b h9 Nc.main_F8as

theorem L8bPlane_of_F9b (h9 : RT1.StF9b) : RT6.StL8bPlane := main_L8bPlane h9 Nc.main_F8as

theorem P16_of_F9b (h9 : RT1.StF9b) : RT4.StP16 := main_P16 h9 Nc.main_F8as

end ThickPoints.Of
