import SubcriticalLimit.A16Main
import SubcriticalLimit.A15Skel

/-! # `StA16` from `StA06` and `StA09` -/

set_option autoImplicit false

namespace SubcriticalLimit.A16

theorem of_A06_A09 {d : ℕ} [NeZero d] (hd : 3 ≤ d) (h6 : Skel.StA06 d) (h9 : Skel.StA09 d) : Skel.StA16 d := main_of hd (A15.of_A06_A09 hd h6 h9)

end SubcriticalLimit.A16
