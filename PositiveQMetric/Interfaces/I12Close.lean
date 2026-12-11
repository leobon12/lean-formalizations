import PositiveQMetric.Interfaces.I12CloseTranslation
import PositiveQMetric.Interfaces.I12CloseTransport

/-!
# IF-12-c: interface I12 (exact covariance, Proposition 13.33) with every input closed

IF-12's `i12_holds` proves `ExactCovarianceStatement p` from three named inputs.
This file discharges all of them:

* `I12RawScaleComparisonInput p (i12PowerProfile p)`: proved, no input
  (`I12RawScaleComparisonInput_holds`, `I12CloseCharacter.lean`);
* `I12RescalingCharacterInput p (i12PowerProfile p)`: proved
  (`I12RescalingCharacterInput_proved` below), from
  `S19RescaledWeakClassInput_holds` (`I12CloseTransport.lean`) and the
  identification `k(r) = r^{ξQ}` (`i12c_character_eq_rpow`);
* `I12TranslationInput p`: proved from the architecture's own premises
  `UniformEstimates p` (I06) and `CanonicalRigidityStatement p` (I11), which the
  input's statement does not carry (`I12TranslationInput_proved`).

`i12_holds_proved` is then `ExactCovarianceStatement p` for every parameter set,
with no input: I06 and I11 stay exactly the premises inside the statement, as
in row I12 of the assembly.
-/

set_option autoImplicit false
noncomputable section

namespace PositiveQMetric.Interfaces

open Assembly

/-- **`I12RescalingCharacterInput`, proved** for the power profile. -/
theorem I12RescalingCharacterInput_proved (p : Parameters) :
    I12RescalingCharacterInput p (i12PowerProfile p) :=
  I12RescalingCharacterInput_holds p (S19RescaledWeakClassInput_holds p)

/-- **`I12TranslationInput`, proved** from I06 and I11 (the premises of
`ExactCovarianceStatement`). -/
theorem I12TranslationInput_proved (p : Parameters) (est : UniformEstimates p)
    (rig : CanonicalRigidityStatement p) : I12TranslationInput p :=
  I12TranslationInput_holds p (S19RescaledWeakClassInput_holds p)
    (S19TranslatedWeakClassInput_holds p) est rig

/-- **Interface I12 (Proposition 13.33 with the simultaneous Weyl extension),
proved with no input**: `i12_holds` with every named input discharged. -/
theorem i12_holds_proved (p : Parameters) : ExactCovarianceStatement p :=
  i12_holds_closed p (S19RescaledWeakClassInput_holds p) (S19TranslatedWeakClassInput_holds p)

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.I12RescalingCharacterInput_proved
#print axioms PositiveQMetric.Interfaces.I12TranslationInput_proved
#print axioms PositiveQMetric.Interfaces.i12_holds_proved
