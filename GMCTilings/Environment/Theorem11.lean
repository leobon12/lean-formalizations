import GMCTilings.Environment.FinalClockLaw

/-!
# Theorem 1.1 from T5 Theorem 6.5

`theorem11_of_exteriorAverages`: **Theorem 1.1** (`Theorem11Statement`) modulo `ExteriorAveragesInput` (T5 Theorem 6.5, Steps 4–5,
GST-W6c), through `translationTrivialityInput_of_exteriorAverages` (GST-W6b) and `theorem11_of_translationTriviality` (GST-W11).
When `exteriorAveragesInput : ExteriorAveragesInput` lands, `theorem11 : Theorem11Statement` is
`theorem11_of_exteriorAverages exteriorAveragesInput`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GMCTilings.Environment

open GMCTilings

/-- **Theorem 1.1 modulo the exterior averages** (T5 Theorem 6.5, Steps 4–5). -/
theorem theorem11_of_exteriorAverages (hE : ExteriorAveragesInput) : Theorem11Statement :=
  theorem11_of_translationTriviality (translationTrivialityInput_of_exteriorAverages hE)

end GMCTilings.Environment
