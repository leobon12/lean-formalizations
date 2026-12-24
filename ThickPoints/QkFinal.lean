import ThickPoints.QkStep
import ThickPoints.QnMain
import ThickPoints.QiMain
import ThickPoints.QjMain
import ThickPoints.QoMain
import ThickPoints.QpMain
import ThickPoints.QqMain

/-!
# M16, M17, M18, M20 without hypotheses

From M15 (`Qk.main_M15`).
-/

set_option autoImplicit false

namespace ThickPoints.Qk

theorem main_M16 : RT8.StM16 := Qn.main_M16_of Qi.main_M9 Qj.main_M10 main_M15
theorem main_M17 : RT8.StM17 := Qo.main_M17 main_M16
theorem main_M18 : RT8.StM18 := Qp.main_M18 main_M17
/-- **Theorem 12.1, (12.1)**, and the strict monotonicity of `alphaC`. -/
theorem main_M20 : RT8.StM20 := Qq.main_M20 main_M18

end ThickPoints.Qk
