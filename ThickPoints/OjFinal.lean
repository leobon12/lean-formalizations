import ThickPoints.OjTheorems
import ThickPoints.OdFinal
import ThickPoints.OfMain
import ThickPoints.OiMain
import ThickPoints.OnMain
import ThickPoints.NgMain
import ThickPoints.NhMain
import ThickPoints.NiMain
import ThickPoints.NjMain
import ThickPoints.NkMain

/-!
# P14, P18 and Theorem 1.1 from the basic steps F8as, F9b, G10

The steps used in `OjMain` and `OjTheorems` are put in, down to `RT1.StF8as` (Lemma 2.1, almost sure form), `RT1.StF9b` (Lemma 2.2) and `RT2.StG10` (Section 4). `Inputs` is the list of the statements which `OjTheorems` needs.
-/

set_option autoImplicit false
noncomputable section
open PositiveQMetric

namespace ThickPoints.Oj

theorem stS1 (f8 : RT1.StF8as) (f9 : RT1.StF9b) : X.StS1 := Nh.main_S1 (Of.main_L8a f9) f8

theorem stS5 (f8 : RT1.StF8as) (f9 : RT1.StF9b) : X.StS5 := Nj.main_S5 (Nh.main_S2 (Of.main_L8a f9) f8) (Ng.main_F10a f8 f9)

theorem stP13 (f8 : RT1.StF8as) (f9 : RT1.StF9b) : RT4.StP13 := Oi.main_P13 (stS1 f8 f9) (stS5 f8 f9) Od.main_E6b f8 f9 (Of.main_L8a f9)

/-- **P14** from F8as and F9b. -/
theorem final_P14 (f8 : RT1.StF8as) (f9 : RT1.StF9b) : RT4.StP14 := main_P14 (stP13 f8 f9)

/-- **P18** from F8as and F9b. -/
theorem final_P18 (f8 : RT1.StF8as) (f9 : RT1.StF9b) : RT4.StP18 :=
  main_P18 (stS1 f8 f9) Ni.main_S3 (stS5 f8 f9) (Nk.main_S6 (stS1 f8 f9)) (Of.main_L8bPlane f9 f8)

/-- The inputs of all the theorems of `OjTheorems`: with `⟨h13, h1, h4, h12, h18⟩ := inputs f8 f9 g10` they are `critical_connectivity h13 h1 h12`, `first_formula h13 h1 h12 h18`, and so on. -/
theorem inputs (f8 : RT1.StF8as) (f9 : RT1.StF9b) (g10 : RT2.StG10) : RT4.StP13 ∧ X.StS1 ∧ X.StS4 ∧ RT2.StG12 ∧ RT4.StP18 :=
  ⟨stP13 f8 f9, stS1 f8 f9, Nj.main_S4 f8, On.main_G12 g10, final_P18 f8 f9⟩

end ThickPoints.Oj
