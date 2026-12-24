import ThickPoints.NcMain
import ThickPoints.NcAs
import ThickPoints.NaMain
import ThickPoints.NbMain

/-!
# Step F8: Lemma 2.1, both statements, without hypotheses
-/

set_option autoImplicit false

namespace ThickPoints.Nc
open RT1

/-- **F8, Lemma 2.1 (i), (ii), (iii).** -/
theorem main_F8 : StF8 := F8_of Na.main_F1 Nb.main_F7

/-- **F8, Lemma 2.1 (iv), the almost sure form.** -/
theorem main_F8as : StF8as := F8as_of_F8 main_F8

end ThickPoints.Nc
