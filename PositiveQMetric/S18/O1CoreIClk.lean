import PositiveQMetric.S18.O1CoreI
import PositiveQMetric.S18.O1FinalClk

/-!
# O1-CoreI, final: the construction's insertion room at records with `ℓp ≤ Hm` (`O1PersCoreInputClk`) PROVED

`O1PersCoreInputClk p` (`S18/O1FinalClk.lean:49`; recount 18's field `core`) is `o1persCoreI_holds_clk`
(`S18/O1CoreI.lean`) at every record with `K₀.ℓp ≤ K₀.Hm`. The restriction is exact: Lemma 13.21's compactness of
C7's unit class, a field of the datum `o1insPLim`, holds iff `ℓp ≤ Hm` (`o1c7UnitClassOK_iff`,
`S18/O1CoreIClassF.lean`).
-/

set_option autoImplicit false

namespace PositiveQMetric

open Assembly Interfaces

/-- **`O1PersCoreInputClk`, PROVED** (no hypothesis). -/
theorem o1persCoreClk_holds (p : Parameters) : O1PersCoreInputClk p := by
  intro K₀ hclk c₁ cstar C N A inner outer work code C0 y hy hann
  exact o1persCoreI_holds_clk p K₀ hclk c₁ cstar C N inner outer work code C0 y hy hann

end PositiveQMetric

#print axioms PositiveQMetric.o1persCoreClk_holds
