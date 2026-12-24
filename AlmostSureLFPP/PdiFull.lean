import AlmostSureLFPP.PdiMain
import AlmostSureLFPP.EvfMain
import AlmostSureLFPP.StpMany
import AlmostSureLFPP.BctMain
import AlmostSureLFPP.BdiMain
import AlmostSureLFPP.KapMain
import AlmostSureLFPP.SolMain
import AlmostSureLFPP.MixMain
import AlmostSureLFPP.MsoMany
import AlmostSureLFPP.MsoMain
import AlmostSureLFPP.CmpMain
import AlmostSureLFPP.CmpRat

/-!
# Step D3 (convergence of point distances): the theorem

`main : Skel.StD3 d`. The four hypotheses of `main_of` are proved for `d = 2`: `b1f_two` (`Evf`), `b3_two` (`Bct`, `Kap`, `Stp`, `Bdi`), `b6_two`, `b6r_two` (`Cmp`, with `Sol`, `Mix`, `Mso`).
-/

set_option autoImplicit false
noncomputable section
open AlmostSureLFPP.Skel

namespace AlmostSureLFPP.Pdi

theorem b1f_two : StB1F 2 := Evf.main 2

theorem b3_two : StB3 2 := b3_of Bct.main_two (Kap.main 2) (Stp.main_b1 (Evf.main_u 2) fun hd => absurd hd (by norm_num)) Bdi.main_two

theorem many_two : StMANY 2 := many_of (Mnw.main 2) b1f_two Mso.b1n_two

theorem b6_two : StB6 2 := Cmp.main_a 2 many_two (Mix.main 2 many_two (Sol.main 2 many_two) Mso.main_a_two) Mso.main_a_two Mso.main_b_two

theorem b6r_two : StB6r 2 := Cmp.main_b 2 b6_two (b5a_of Mso.main_b_two)

/-- **Step D3, compact convolution, every `d ≥ 2`** -/
theorem main (d : ℕ) : Skel.StD3 d := main_of d b1f_two b3_two b6_two b6r_two

end AlmostSureLFPP.Pdi
