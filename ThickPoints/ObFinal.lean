import ThickPoints.ObMain
import ThickPoints.OaMain

/-! Step E3a, without hypothesis: E2 is `ThickPoints.Oa.main_E2`. -/

namespace ThickPoints.Ob

/-- **E3a**: routes and chains at one outcome. -/
theorem main_E3a : RT3.StE3a := main_E3a_of Oa.main_E2

end ThickPoints.Ob
