import ThickPoints.OgMain
import ThickPoints.OeMain

/-! # L8c with L6 inserted: L8c follows from `RT1.StF9b` -/

set_option autoImplicit false

namespace ThickPoints.Og

/-- **L8c**, from F9b. -/
theorem main_L8c.{u} (h9 : RT1.StF9b) : RT6.StL8c.{u} := main_L8c_of.{u} (Oe.main_L6 h9)

end ThickPoints.Og
