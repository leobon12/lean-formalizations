import GMCTilings.Environment.Theorem11
import GMCTilings.Environment.ExtAvgMain

/-!
# Theorem 1.1, with no hypotheses

GST-W6b's `Environment.theorem11_of_exteriorAverages` (T5 Theorem 6.5 reduced to `ExteriorAveragesInput`, with
`LBMStationarityInput` proved) applied to GST-W6c's `Environment.exteriorAveragesInput` (Steps 4–5 of Theorem 6.5).
Every other input of Theorem 1.1 is proved in the committed blocks (rulings G24, G28, G32).
-/

set_option autoImplicit false

namespace GMCTilings.Environment

/-- **Theorem 1.1** (quenched convergence of GMC-sampled tilings in every dimension `d ≥ 3`), unconditionally. -/
theorem theorem11_proof : Theorem11Statement :=
  theorem11_of_exteriorAverages exteriorAveragesInput

end GMCTilings.Environment
