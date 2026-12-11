import PositiveQMetric.S18.O1FinalClk
import PositiveQMetric.S18.O1Dens

/-!
# O1-FinalClk, part 2: the density input discharged

O1-Dens (de0ce5411) proves `o1pers4Dens_holds : O1Pers4DensInput p D E c` with no hypothesis beyond the gate's. So
`O1FinalDensInput` holds (`o1final_dens_holds`), and the wiring needs only the construction and the witnesses:

* `o1final_holds_clk_D : O1PersCoreInputClk p → O1FinalWitInput p → O1CertSConstructInputClk p`;
* `o1final_holds_D : O1PersCoreInputI p → O1FinalWitInput p → O1CertSConstructInputAll p`.
-/

set_option autoImplicit false
noncomputable section

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- **The density input for every gate input, PROVED** (O1-Dens). -/
theorem o1final_dens_holds (p : Parameters) : O1FinalDensInput p :=
  fun hQ D E _ _ hE hEpre c hc => o1pers4Dens_holds p hQ D E hE hEpre c hc

/-- **Lemma 13.28's construction input for the records with `ℓp ≤ Hm`, from the restricted construction and the
witnesses.** -/
theorem o1final_holds_clk_D (p : Parameters) (HP : O1PersCoreInputClk p) (HW : O1FinalWitInput p) :
    O1CertSConstructInputClk p :=
  o1final_holds_clk p HP HW (o1final_dens_holds p)

/-- The unrestricted wiring with the density discharged. -/
theorem o1final_holds_D (p : Parameters) (HP : O1PersCoreInputI p) (HW : O1FinalWitInput p) :
    O1CertSConstructInputAll p :=
  o1final_holds p HP HW (o1final_dens_holds p)

end PositiveQMetric

#print axioms PositiveQMetric.o1final_dens_holds
#print axioms PositiveQMetric.o1final_holds_clk_D
#print axioms PositiveQMetric.o1final_holds_D
