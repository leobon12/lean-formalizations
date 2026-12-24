import ThickPoints.OtMain
import ThickPoints.OsMain
import ThickPoints.OdFinal
import ThickPoints.OfMain
import ThickPoints.OiMain
import ThickPoints.OjMain
import ThickPoints.OnMain
import ThickPoints.NcFinal
import ThickPoints.NgMain
import ThickPoints.NhMain
import ThickPoints.NjMain

/-! D18 and D18c from F9b and G10; the other steps are put in. -/

set_option autoImplicit false
namespace ThickPoints.Ot

theorem suppliers (h9 : RT1.StF9b) (h10 : RT2.StG10) : X.StS1 ∧ RT2.StG12 ∧ RT4.StP14 ∧ X.StS2 ∧ RT5.StD18b := by
  have h8 : RT6.StL8a.{0} := Of.main_L8a h9
  have s1 : X.StS1 := Nh.main_S1 h8 Nc.main_F8as
  have s2 : X.StS2 := Nh.main_S2 h8 Nc.main_F8as
  have g : RT2.StG12 := On.main_G12 h10
  have p : RT4.StP14 := Oj.main_P14 (Oi.main_P13 s1 (Nj.main_S5 s2 (Ng.main_F10a Nc.main_F8as h9)) Od.main_E6b Nc.main_F8as h9 h8)
  exact ⟨s1, g, p, s2, Os.main_D18b_of s1 g p Od.main_E6b h9⟩

theorem D18_of (h9 : RT1.StF9b) (h10 : RT2.StG10) : RT5.StD18 :=
  let ⟨s1, g, p, s2, b⟩ := suppliers h9 h10; main_D18 s1 g p s2 b

theorem D18c_of (h9 : RT1.StF9b) (h10 : RT2.StG10) : RT5.StD18c :=
  let ⟨s1, g, p, s2, b⟩ := suppliers h9 h10; main_D18c s1 g p s2 b

end ThickPoints.Ot
